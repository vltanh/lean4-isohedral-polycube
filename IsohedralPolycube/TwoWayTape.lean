module

public import IsohedralPolycube.TapeComposition

@[expose] public section

namespace IsohedralPolycube.TwoWay

/-- A two-way read-only finite control emits at most one bit per transition.
Bits are accumulated at the front, so emitting a field backwards writes
its prefix encoding in ordinary reading order. -/
inductive Action (Q : Type) where
  | stop
  | go (next : Q) (right : Bool) (emit : Option Bool)

abbrev Program (Q : Type) := Q → Option Bool → Action Q

/-- The left part is reversed, the right part starts under the head, and
the emissions are listed in chronological order. A successful halt is
at the right end marker. Wires are the two bits and the ambient blank. -/
inductive Run {Q : Type} (p : Program Q) : Q → Word → Word → Word → ℕ → Word → Prop where
  | stop {q l o} (h : p q none = .stop) : Run p q l [] o 0 o.reverse
  | right {q q' l r o b e k w} (h : p q (some b) = .go q' true e)
      (tail : Run p q' (b::l) r (o ++ e.toList) k w) :
      Run p q l (b::r) o (k+1) w
  | left {q q' l r o b e k w} (h : p q r.head? = .go q' false e)
      (tail : Run p q' l (b::r) (o ++ e.toList) k w) :
      Run p q (b::l) r o (k+1) w

abbrev Rule (Q : Type) := Q → Option Bool → Option (Q × Option Bool × Bool)

inductive Steps {Q : Type} (p : Rule Q) : Q → Tape → ℕ → Q → Tape → Prop where
  | refl (s t) : Steps p s t 0 s t
  | next {s t s' c r k f u} (h : p s t.here = some (s',c,r))
      (tail : Steps p s' (t.move c r) k f u) : Steps p s t (k+1) f u

theorem Steps.one {Q} {p : Rule Q} {s s' t c r}
    (h : p s t.here = some (s',c,r)) : Steps p s t 1 s' (t.move c r) :=
  .next h (.refl _ _)

theorem Steps.append {Q} {p : Rule Q} {s t k s' t' f u j}
    (h : Steps p s t k s' t') (h' : Steps p s' t' j f u) :
    Steps p s t (k+j) f u := by
  induction h with
  | refl => simpa using h'
  | next rule _ ih =>
    simpa only [Nat.succ_add] using Steps.next rule (ih h')

private inductive State (Q : Type) where
  | work (q : Q)
  | toDivider (q : Q) (dir : Bool) (saved : Option Bool) (emit : Bool)
  | toOutput (q : Q) (dir : Bool) (saved : Option Bool) (emit : Bool)
  | fromOutput (q : Q) (dir : Bool) (saved : Option Bool)
  | toMarker (q : Q) (dir : Bool) (saved : Option Bool)
  | clean | rewind | finish
  deriving Fintype

/-- The input remains on the right of a blank divider. To emit, mark the
current input cell blank, retaining its previous contents in finite control.
Cross the divider, append on the far left, and shuttle back to the mark. -/
private def native {Q} (p : Program Q) : Rule (State Q)
  | .work q, x =>
    match p q x with
    | .stop => some (.clean,none,false)
    | .go j d none => some (.work j,x,d)
    | .go j d (some b) => some (.toDivider j d x b,none,false)
  | .toDivider q d x b, some t => some (.toDivider q d x b,some t,false)
  | .toDivider q d x b, none => some (.toOutput q d x b,none,false)
  | .toOutput q d x b, some t => some (.toOutput q d x b,some t,false)
  | .toOutput q d x b, none => some (.fromOutput q d x,some b,true)
  | .fromOutput q d x, some t => some (.fromOutput q d x,some t,true)
  | .fromOutput q d x, none => some (.toMarker q d x,none,true)
  | .toMarker q d x, some t => some (.toMarker q d x,some t,true)
  | .toMarker q d x, none => some (.work q,x,d)
  | .clean, some _ => some (.clean,none,false)
  | .clean, none => some (.rewind,none,false)
  | .rewind, some b => some (.rewind,some b,false)
  | .rewind, none => some (.finish,none,true)
  | .finish, _ => none

abbrev Cells := List (Option Bool)
def syms (w : Word) : Cells := w.map some
def lookR (L R : Cells) : Tape := ⟨L,R.head?.join,R.tail⟩
def lookL (L R : Cells) : Tape := ⟨L.tail,L.head?.join,R⟩
private def focus (l r o : Word) := lookR (syms l ++ none :: syms o) (syms r ++ [none])

@[simp] theorem syms_cons (b : Bool) (w : Word) :
    syms (b::w) = some b :: syms w := rfl

@[simp] theorem syms_append (v w : Word) : syms (v++w) = syms v ++ syms w := by
  simp [syms]

@[simp] theorem syms_rev (w : Word) : (syms w).reverse = syms w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [syms_cons, List.reverse_cons, syms_append, ih]
    rfl

theorem walkR {Q} (p : Rule Q) (s : Q) (pass : ∀ b, p s (some b) = some (s,some b,true))
    (w : Word) (L R : Cells) :
    Steps p s (lookR L (syms w ++ R)) w.length s (lookR (syms w.reverse ++ L) R) := by
  induction w generalizing L with
  | nil => exact .refl _ _
  | cons b w ih =>
    have step := Steps.next (t := lookR L (some b :: (syms w ++ R))) (pass b)
      (ih (some b::L))
    simpa [List.reverse_cons,List.append_assoc,syms] using step

theorem walkL {Q} (p : Rule Q) (s : Q) (pass : ∀ b, p s (some b) = some (s,some b,false))
    (w : Word) (L R : Cells) :
    Steps p s (lookL (syms w ++ L) R) w.length s (lookL L (syms w.reverse ++ R)) := by
  induction w generalizing R with
  | nil => exact .refl _ _
  | cons b w ih =>
    have step := Steps.next (t := lookL (some b :: (syms w ++ L)) R) (pass b)
      (ih (some b::R))
    simpa [List.reverse_cons,List.append_assoc,syms] using step

private theorem eraseL {Q} (p : Program Q) (w : Word) (L R : Cells) :
    Steps (native p) .clean (lookL (syms w ++ L) R) w.length .clean
      (lookL L (List.replicate w.length none ++ R)) := by
  induction w generalizing R with
  | nil => exact .refl _ _
  | cons b w ih =>
    have step := Steps.next (p := native p) (s := .clean)
      (t := lookL (some b :: (syms w ++ L)) R) (c := none) (r := false) rfl (ih (none::R))
    have pad : List.replicate w.length (none : Option Bool) ++ [none] =
        List.replicate (w.length+1) none := by rw [List.replicate_add]; simp
    simpa [List.length_cons,← pad,List.append_assoc] using step

/-- One variable-length emission, stopping just before restoration of the
temporarily blank input cell. The two complete round trips are charged. -/
private theorem shuttle {Q} (p : Program Q) (q j : Q) (l o : Word) (R : Cells)
    (x : Option Bool) (b d : Bool) (h : p q x = .go j d (some b)) :
    Steps (native p) (.work q) (lookR (syms l ++ none::syms o) (x::R))
      (4+2*(l.length+o.length)) (.toMarker j d x)
      (lookR (syms l ++ none::syms (o++[b])) (none::R)) := by
  let n := native p
  let S := State.toDivider j d x b
  let T := State.toOutput j d x b
  let U := State.fromOutput j d x
  let W := State.toMarker j d x
  have m₁ : Steps n (.work q) (lookR (syms l ++ none::syms o) (x::R)) 1 S
      (lookL (syms l ++ none::syms o) (none::R)) :=
    Steps.one (p := n) (s := .work q) (t := lookR (syms l ++ none::syms o) (x::R))
      (s' := S) (c := none) (r := false) (by simp [n, native, lookR, h, S])
  let A := syms l.reverse ++ none::R
  have m₂ : Steps n S (lookL (syms l ++ none::syms o) (none::R)) l.length S
      (lookL (none::syms o) A) := walkL n S (fun _ => rfl) l _ _
  have m₃ : Steps n S (lookL (none::syms o) A) 1 T (lookL (syms o) (none::A)) :=
    Steps.one (p := n) (s := S) (t := lookL (none::syms o) A) (s' := T)
      (c := none) (r := false) rfl
  let B := syms o.reverse ++ none::A
  have m₄ : Steps n T (lookL (syms o) (none::A)) o.length T (lookL [] B) := by
    simpa [B] using walkL n T (fun _ => rfl) o [] (none::A)
  have m₅ : Steps n T (lookL [] B) 1 U (lookR [some b] B) :=
    Steps.one (p := n) (s := T) (t := lookL [] B) (s' := U) (c := some b) (r := true) rfl
  have m₆ : Steps n U (lookR [some b] B) o.length U (lookR (syms (o++[b])) (none::A)) := by
    simpa [B,syms] using walkR n U (fun _ => rfl) o.reverse [some b] (none::A)
  have m₇ : Steps n U (lookR (syms (o++[b])) (none::A)) 1 W (lookR (none::syms (o++[b])) A) :=
    Steps.one (p := n) (s := U) (t := lookR (syms (o++[b])) (none::A)) (s' := W)
      (c := none) (r := true) rfl
  have m₈ : Steps n W (lookR (none::syms (o++[b])) A) l.length W
      (lookR (syms l ++ none::syms (o++[b])) (none::R)) := by
    simpa [A] using walkR n W (fun _ => rfl) l.reverse (none::syms (o++[b])) (none::R)
  have all := ((((((m₁.append m₂).append m₃).append m₄).append m₅).append m₆).append m₇).append m₈
  convert all using 1 <;> omega

private theorem read_focus (l r o : Word) : (focus l r o).here = r.head? := by
  cases r <;> rfl

private theorem restore {Q} (p : Program Q) (q j : Q) (d : Bool) (l r o : Word) (e : Option Bool)
    (h : p q r.head? = .go j d e) :
    ∃ k ≤ 5+2*(l.length+o.length), Steps (native p) (.work q) (focus l r o) k (.work j)
      ((focus l r (o++e.toList)).move r.head? d) := by
  have whole : syms r ++ [none] = r.head? :: (syms r ++ [none]).tail := by cases r <;> rfl
  cases e with
  | none =>
    refine ⟨1,by omega,?_⟩
    simpa using (Steps.one (p := native p) (s := .work q) (t := focus l r o)
      (s' := .work j) (c := r.head?) (r := d) (by rw [read_focus]; simp [native,h]))
  | some b =>
    let L := syms l ++ none::syms (o++[b])
    let R := (syms r ++ [none]).tail
    have first := shuttle p q j l o R r.head? b d h
    have last : Steps (native p) (.toMarker j d r.head?) (lookR L (none::R)) 1 (.work j)
        ((lookR L (none::R)).move r.head? d) := Steps.one rfl
    refine ⟨5 + 2 * (l.length + o.length), Nat.le_refl _, ?_⟩
    have same : ((lookR L (none::R)).move r.head? d) =
        ((lookR L (r.head?::R)).move r.head? d) := by cases d <;> rfl
    have all := first.append last
    rw [same] at all
    change Steps _ _ (lookR _ _) _ _ ((lookR _ _).move _ _)
    rw [whole]
    rw [show 5 + 2 * (l.length + o.length) = 4 + 2 * (l.length + o.length) + 1 by omega]
    exact all

private theorem focus_right (l r o : Word) (b : Bool) :
    (focus l (b::r) o).move (some b) true = focus (b::l) r o := rfl

private theorem focus_left (l r o : Word) (b : Bool) :
    (focus (b::l) r o).move r.head? false = focus l (b::r) o := by cases r <;> rfl

private theorem blank_tail (w : Word) (n i : ℕ) :
    (syms w ++ List.replicate n none)[i]?.join = (syms w)[i]?.join := by
  induction w generalizing i with
  | nil =>
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem padded_input (w : Word) (n : ℕ) :
    (lookR [none] (syms w ++ List.replicate (n+1) none)).Agrees (.input w) := by
  constructor
  · intro i
    cases i with
    | zero => rfl
    | succ i => simp [lookR,Tape.input]
  · cases w with
    | nil => simp [lookR,syms,Tape.input,List.replicate_succ]
    | cons => rfl
  · intro i
    cases w with
    | nil =>
      simpa [lookR,syms,Tape.input,List.replicate_succ] using blank_tail [] n i
    | cons b xs =>
      exact blank_tail xs (n+1) i

private theorem finish_run {Q} (p : Program Q) (q : Q) (l o : Word) (h : p q none = .stop) :
    ∃ t, Steps (native p) (.work q) (focus l [] o) (l.length+o.length+3) .finish t ∧
      t.Agrees (.input o.reverse) := by
  let n := native p
  have a : Steps n (.work q) (focus l [] o) 1 .clean (lookL (syms l ++ none::syms o) [none]) :=
    Steps.one (p := n) (s := .work q) (t := focus l [] o) (s' := .clean)
      (c := none) (r := false) (by simp [n, native, h, focus, lookR, syms])
  let P := List.replicate l.length (none : Option Bool) ++ [none]
  have b : Steps n .clean (lookL (syms l ++ none::syms o) [none]) l.length .clean
      (lookL (none::syms o) P) := eraseL p l _ _
  have c : Steps n .clean (lookL (none::syms o) P) 1 .rewind (lookL (syms o) (none::P)) :=
    Steps.one (p := n) (s := .clean) (t := lookL (none::syms o) P) (s' := .rewind)
      (c := none) (r := false) rfl
  have d : Steps n .rewind (lookL (syms o) (none::P)) o.length .rewind
      (lookL [] (syms o.reverse ++ none::P)) := by
    simpa using walkL n .rewind (fun _ => rfl) o [] (none::P)
  have f : Steps n .rewind (lookL [] (syms o.reverse ++ none::P)) 1 .finish
      (lookR [none] (syms o.reverse ++ none::P)) :=
    Steps.one (p := n) (s := .rewind) (t := lookL [] (syms o.reverse ++ none::P))
      (s' := .finish) (c := none) (r := true) rfl
  refine ⟨lookR [none] (syms o.reverse ++ none::P), ?_, ?_⟩
  · convert (((a.append b).append c).append d).append f using 1 <;> omega
  · have pad : none :: P = List.replicate (l.length+2) none := by
      dsimp [P]
      rw [show l.length+2=(l.length+1)+1 by omega,List.replicate_succ]
      congr 1
      rw [List.replicate_add]
      simp
    rw [pad]
    exact padded_input o.reverse (l.length+1)

private theorem simulate {Q} {p : Program Q} {q l r o k w} (run : Run p q l r o k w)
    (B : ℕ) (room : l.length+r.length+o.length+k ≤ B) :
    ∃ j ≤ (2*B+6)*(k+1), ∃ t, Steps (native p) (.work q) (focus l r o) j .finish t ∧
      t.Agrees (.input w) := by
  induction run with
  | @stop q l o h =>
    obtain ⟨t,h₁,h₂⟩ := finish_run p q l o h
    refine ⟨_,?_,t,h₁,h₂⟩
    simp only [List.length_nil,Nat.add_zero] at room
    omega
  | @right q q' l r o b e k w h tail ih =>
    have one : e.toList.length ≤ 1 := by cases e <;> simp
    have room' : (b::l).length+r.length+(o++e.toList).length+k ≤ B := by
      simp only [List.length_cons,List.length_append] at room ⊢
      omega
    obtain ⟨j,hj,t,steps,res⟩ := ih room'
    obtain ⟨i,hi,first⟩ := restore p q q' true l (b::r) o e h
    rw [show (b::r).head?=some b by rfl,focus_right] at first
    refine ⟨i+j,?_,t,first.append steps,res⟩
    simp only [List.length_cons] at room
    rw [Nat.mul_succ]
    omega
  | @left q q' l r o b e k w h tail ih =>
    have one : e.toList.length ≤ 1 := by cases e <;> simp
    have room' : l.length+(b::r).length+(o++e.toList).length+k ≤ B := by
      simp only [List.length_cons,List.length_append] at room ⊢
      omega
    obtain ⟨j,hj,t,steps,res⟩ := ih room'
    obtain ⟨i,hi,first⟩ := restore p q q' false (b::l) r o e h
    rw [focus_left] at first
    refine ⟨i+j,?_,t,first.append steps,res⟩
    simp only [List.length_cons] at hi room
    rw [Nat.mul_succ]
    omega

/-- The finite typed control has a binary-tape realization. State zero dispatches
the initial rule; all other states directly encode typed controls. -/
noncomputable def concrete {Q : Type} [Fintype Q] (p : Rule Q) (initial : Q) : Machine where
  n := Fintype.card Q
  rule i x :=
    let q := Fin.cases initial (Fintype.equivFin Q).symm i
    match p q x with
    | none => .halt true
    | some (s,w,d) => .step ((Fintype.equivFin Q) s).succ w d

theorem lower {Q} [Fintype Q] (p : Rule Q) (initial : Q)
    {q t k f u} (h : Steps p q t k f u) (halt : p f u.here = none)
    (j : Fin (Fintype.card Q+1)) (hj : Fin.cases initial (Fintype.equivFin Q).symm j = q)
    (t' : Tape) (agree : t'.Agrees t) :
    ∃ v, (concrete p initial).Writes j t' k v ∧ v.Agrees u := by
  induction h generalizing j t' with
  | refl =>
    refine ⟨_,.stop (b := true) ?_,agree⟩
    simp [concrete,hj,agree.readEq,halt]
  | @next s t s' b d k f u h tail ih =>
    obtain ⟨v,hv,good⟩ := ih halt ((Fintype.equivFin Q s').succ) (by simp) (t'.move b d)
      (agree.move b d)
    refine ⟨v,.step (s' := ((Fintype.equivFin Q s').succ)) (c := b) (r := d) ?_ hv,good⟩
    simp [concrete,hj,agree.readEq,h]

private theorem polynomial_clock (L k C d : ℕ) (hk : k ≤ C*(L+1)^d) :
    (2*(L+k)+6)*(k+1) ≤ (2*C+8)*(C+1)*(L+1)^(2*(d+1)) := by
  let X := (L+1)^(d+1)
  have x1 : 1 ≤ X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have xd : (L+1)^d ≤ X := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have xl : L+1 ≤ X := by simpa [X] using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1≤d+1 by omega)
  have kx := hk.trans (Nat.mul_le_mul_left C xd)
  have a : 2*(L+k)+6 ≤ (2*C+8)*X := by nlinarith
  have b : k+1 ≤ (C+1)*X := by nlinarith
  calc
    _ ≤ ((2*C+8)*X)*((C+1)*X) := Nat.mul_le_mul a b
    _ = (2*C+8)*(C+1)*(L+1)^(2*(d+1)) := by rw [Nat.mul_comm 2 (d+1),pow_mul]; dsimp [X]; ring

/-- For a two-way program, choose one finite binary Turing machine for all
inputs and executions. The count includes both shuttles for every bit and
the final removal of the source word. -/
theorem singleTape_of_run {Q : Type} [Fintype Q] (p : Program Q) (initial : Q) :
    ∃ m : Machine, ∀ (input output : Word) (k : ℕ),
      Run p initial [] input [] k output →
      ∃ j ≤ (2*(input.length+k)+6)*(k+1), ∃ v,
        m.Writes 0 (.input input) j v ∧ v.Agrees (.input output) := by
  classical
  refine ⟨concrete (native p) (.work initial),?_⟩
  intro input output k trace
  obtain ⟨j,hj,t,steps,out⟩ := simulate trace (input.length+k) (by simp)
  have ini : (focus [] input []).Agrees (.input input) := padded_input _ 0
  have back : (.input input : Tape).Agrees (focus [] input []) :=
    ⟨fun i => (ini.leftEq i).symm,ini.readEq.symm,fun i => (ini.rightEq i).symm⟩
  obtain ⟨v,hv,e⟩ := lower (native p) (.work initial) steps rfl 0 rfl _ back
  exact ⟨j,hj,v,hv,fun i => (e.leftEq i).trans (out.leftEq i),e.readEq.trans out.readEq,
    fun i => (e.rightEq i).trans (out.rightEq i)⟩

/-- A time-bounded two-way read-only transduction is realized on the exact
single binary tape used by the recognition theorem, including output cleanup. -/
theorem polynomialWriter_of_run {A Q : Type} [Fintype Q] (p : Program Q) (initial : Q)
    (input output : A → Word) (C d : ℕ)
    (run : ∀ a, ∃ k ≤ C*((input a).length+1)^d, Run p initial [] (input a) [] k (output a)) :
    PolynomialWriter input output := by
  obtain ⟨m,sim⟩ := singleTape_of_run p initial
  refine ⟨m,(2*C+8)*(C+1),2*(d+1),?_⟩
  intro a
  obtain ⟨k,hk,trace⟩ := run a
  obtain ⟨j,hj,v,steps,out⟩ := sim _ _ k trace
  exact ⟨j,v,hj.trans (polynomial_clock _ _ _ _ hk),steps,out⟩

end IsohedralPolycube.TwoWay
