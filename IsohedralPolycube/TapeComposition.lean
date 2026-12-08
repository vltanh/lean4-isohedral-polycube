module

public import IsohedralPolycube.FormulaCode

@[expose] public section

namespace IsohedralPolycube

/-- The finite lists representing each half of the tape can end in blank cells. -/
private def RayEq (xs ys : List (Option Bool)) : Prop :=
  ∀ i : ℕ, xs[i]?.join = ys[i]?.join

/-- Two tapes have the same doubly infinite contents relative to their heads. -/
structure Tape.Agrees (x y : Tape) : Prop where
  leftEq : ∀ i : ℕ, x.left[i]?.join = y.left[i]?.join
  readEq : x.here = y.here
  rightEq : ∀ i : ℕ, x.right[i]?.join = y.right[i]?.join

private theorem ray_cons {xs ys} (h : RayEq xs ys) (c : Option Bool) :
    RayEq (c :: xs) (c :: ys) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => simpa using h i

private theorem ray_tail {xs ys} (h : RayEq xs ys) : RayEq xs.tail ys.tail := by
  intro i
  simpa only [List.getElem?_tail] using h (i+1)

private theorem ray_head {xs ys} (h : RayEq xs ys) : xs.head?.join = ys.head?.join := by
  simpa only [List.head?_eq_getElem?] using h 0

theorem Tape.Agrees.move {x y : Tape} (h : x.Agrees y) (c : Option Bool) (r : Bool) :
    (x.move c r).Agrees (y.move c r) := by
  cases r with
  | false => exact ⟨ray_tail h.leftEq, ray_head h.leftEq, ray_cons h.rightEq c⟩
  | true => exact ⟨ray_cons h.leftEq c, ray_head h.rightEq, ray_tail h.rightEq⟩

theorem Machine.run_agrees (m : Machine) (k : ℕ) (s : Fin (m.n+1))
    {x y : Tape} (h : x.Agrees y) : m.run k s x = m.run k s y := by
  induction k generalizing s x y with
  | zero => rfl
  | succ k ih =>
    simp only [Machine.run, h.readEq]
    cases m.rule s y.here with
    | halt b => rfl
    | step t c r => exact ih t (h.move c r)

def Tape.input (w : Word) : Tape := ⟨[], w.head?, w.tail.map some⟩

private def Tape.span (t : Tape) := t.left.length + 1 + t.right.length

private theorem span_move (t : Tape) (c : Option Bool) (r : Bool) :
    (t.move c r).span ≤ t.span+1 := by
  cases r <;> simp [Tape.span, Tape.move, List.length_tail] <;> omega

private theorem span_input (w : Word) : (Tape.input w).span ≤ w.length+1 := by
  cases w <;> simp [Tape.input, Tape.span]
  omega

/-- Every nonblank output symbol fits on the part of the tape already allocated. -/
private theorem length_le_span {t : Tape} {w : Word} (h : t.Agrees (.input w)) :
    w.length ≤ t.span := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a bs =>
    have hr : bs.length ≤ t.right.length := by
      by_contra! bad
      have e := h.rightEq t.right.length
      change t.right[t.right.length]?.join = (bs.map some)[t.right.length]?.join at e
      rw [List.getElem?_eq_none (le_refl _), List.getElem?_map,
        List.getElem?_eq_getElem bad] at e
      cases e
    simp only [List.length_cons, Tape.span]
    omega

/-- A writer makes exactly `k` move/write steps before reaching a halt instruction. -/
inductive Machine.Writes (m : Machine) : Fin (m.n+1) → Tape → ℕ → Tape → Prop where
  | stop {s : Fin (m.n+1)} {t : Tape} {b : Bool} (h : m.rule s t.here = .halt b) : m.Writes s t 0 t
  | step {s : Fin (m.n+1)} {t : Tape} {s' : Fin (m.n+1)} {c : Option Bool}
      {r : Bool} {k : ℕ} {out : Tape} (h : m.rule s t.here = .step s' c r)
      (tail : m.Writes s' (t.move c r) k out) : m.Writes s t (k+1) out

private theorem Machine.Writes.span_le {m : Machine} {s t k out}
    (h : m.Writes s t k out) : out.span ≤ t.span+k := by
  induction h with
  | stop _ => simp
  | @step s t s' c r k out _ _ ih =>
    have stepBound := span_move t c r
    omega

/-- A polynomial-time writer in the same tape/state model used for recognition.
It finishes with its head on the first output bit, surrounded by blank tape. -/
def PolynomialWriter {A : Type} (input output : A → Word) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ t out,
    t ≤ c*((input a).length+1)^k ∧ m.Writes 0 (.input (input a)) t out ∧
      out.Agrees (.input (output a))

def leftState (a b : Machine) (i : Fin (a.n+1)) : Fin ((a.n+1)+b.n+1) :=
  (finSumFinEquiv (m := a.n + 1) (n := b.n + 1)) (Sum.inl i)

def rightState (a b : Machine) (j : Fin (b.n+1)) : Fin ((a.n+1)+b.n+1) :=
  (finSumFinEquiv (m := a.n + 1) (n := b.n + 1)) (Sum.inr j)

def copyOp {n m} (f : Fin (n+1) → Fin (m+1)) : Op n → Op m
  | .halt b => .halt b
  | .step s c r => .step (f s) c r

/-- At a writer halt, dispatch the initial decision instruction on the current
cell. The head therefore need not make a spurious move at the handoff. -/
def Machine.thenRun (a b : Machine) : Machine where
  n := (a.n+1)+b.n
  rule s c :=
    match (finSumFinEquiv.symm s : Fin (a.n+1) ⊕ Fin (b.n+1)) with
    | .inl i => match a.rule i c with
      | .halt _ => copyOp (rightState a b) (b.rule 0 c)
      | .step j d r => .step (leftState a b j) d r
    | .inr j => copyOp (rightState a b) (b.rule j c)

private theorem left_rule (a b : Machine) (s : Fin (a.n+1)) (c : Option Bool) :
    (a.thenRun b).rule (leftState a b s) c =
      match a.rule s c with
      | .halt _ => copyOp (rightState a b) (b.rule 0 c)
      | .step j d r => .step (leftState a b j) d r := by
  simp only [Machine.thenRun, leftState, Equiv.symm_apply_apply]

private theorem right_rule (a b : Machine) (s : Fin (b.n+1)) (c : Option Bool) :
    (a.thenRun b).rule (rightState a b s) c = copyOp (rightState a b) (b.rule s c) := by
  simp only [Machine.thenRun, rightState, Equiv.symm_apply_apply]

private theorem right_run (a b : Machine) (k : ℕ) (s : Fin (b.n+1)) (t : Tape) :
    (a.thenRun b).run k (rightState a b s) t = b.run k s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    simp only [Machine.run, right_rule]
    cases b.rule s t.here with
    | halt ans => rfl
    | step s' d r => exact ih s' (t.move d r)

/-- Exact time accounting for the joined machine on one tape. -/
theorem Machine.Writes.thenRun {a : Machine} (b : Machine) {s t k out}
    (h : a.Writes s t k out) (f : ℕ) :
    (a.thenRun b).run (k+f) (leftState a b s) t = b.run f 0 out := by
  induction h with
  | @stop s t ans halts =>
    rw [Nat.zero_add]
    cases f with
    | zero => rfl
    | succ f =>
      simp only [Machine.run, left_rule, halts]
      cases b.rule 0 t.here with
      | halt v => rfl
      | step s' d r => exact right_run a b f s' (t.move d r)
  | @step s t s' d r k out moves tail ih =>
    simp only [Nat.succ_add, Machine.run, left_rule, moves]
    exact ih

private theorem run_more {m : Machine} {k K : ℕ} (bound : k ≤ K) {s t b}
    (h : m.run k s t = some b) : m.run K s t = some b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le bound
  clear bound
  induction k generalizing s t with
  | zero => simp [Machine.run] at h
  | succ k ih =>
    rw [Nat.succ_add, Machine.run]
    rw [Machine.run] at h
    cases e : m.rule s t.here with
    | halt b' => simpa [e] using h
    | step s' c r =>
      apply ih
      simpa [e] using h

private theorem combined_time (L c k d j n t : ℕ)
    (ht : t ≤ c*(L+1)^k) (hn : n ≤ (L+1)+t) :
    t + d*(n+1)^j ≤ (c+d*(c+2)^j)*(L+1)^(k+(k+1)*j+1) := by
  let x := L+1
  have hx : 0 < x := Nat.succ_pos L
  have hP : 1 ≤ x^(k+1) := Nat.one_le_pow _ _ hx
  have hL : x ≤ x^(k+1) := by
    simpa using (Nat.pow_le_pow_right hx (show 1 ≤ k+1 by omega))
  have hk : x^k ≤ x^(k+1) := Nat.pow_le_pow_right hx (by omega)
  have tP : t ≤ c*x^(k+1) := ht.trans (Nat.mul_le_mul_left _ hk)
  have nP : n+1 ≤ (c+2)*x^(k+1) := by
    change n ≤ x+t at hn
    nlinarith [hL, hP, tP]
  let e := k+(k+1)*j+1
  have h1 : x^k ≤ x^e := Nat.pow_le_pow_right hx (by dsimp [e]; omega)
  have h2 : x^((k+1)*j) ≤ x^e := Nat.pow_le_pow_right hx (by dsimp [e]; omega)
  calc
    _ ≤ c*x^e + d*((c+2)*x^(k+1))^j :=
      Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ h1))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nP _))
    _ = c*x^e + (d*(c+2)^j)*x^((k+1)*j) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ c*x^e + (d*(c+2)^j)*x^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
    _ = _ := by change _ = (c+d*(c+2)^j)*x^e; ring

/-- Closure under an explicitly time-bounded, single-tape, word-writing
reduction. Output length is derived from the writer's trajectory. -/
theorem binaryPolytime_precompose {A B : Type} (input : A → Word) (code : B → Word)
    (f : A → B) (test : B → Prop) (writer : PolynomialWriter input (fun a => code (f a)))
    (decision : BinaryPolytime code test) : BinaryPolytime input (fun a => test (f a)) := by
  obtain ⟨w,c,k,hw⟩ := writer
  obtain ⟨m,d,j,hm⟩ := decision
  refine ⟨w.thenRun m,c+d*(c+2)^j,k+(k+1)*j+1,?_⟩
  intro a
  obtain ⟨t,out,ht,steps,results⟩ := hw a
  obtain ⟨b,htest,hspec⟩ := hm (f a)
  refine ⟨b,?_,hspec⟩
  let fuel := d*((code (f a)).length+1)^j
  have outBound : (code (f a)).length ≤ ((input a).length+1)+t :=
    (length_le_span results).trans (steps.span_le.trans
      (Nat.add_le_add_right (span_input _) _))
  have joined := steps.thenRun m fuel
  have start : leftState w m 0 = 0 := Fin.ext (by simp [leftState])
  rw [start, m.run_agrees fuel 0 results] at joined
  change m.run fuel 0 (.input (code (f a))) = some b at htest
  exact run_more (combined_time _ _ _ _ _ _ _ ht outBound) (joined.trans htest)

/-- Move an entire writer execution to a tape with the same contents and
head. The concrete output may differ only in its stored blank padding. -/
theorem Machine.Writes.agrees {m : Machine} {s t k out} (h : m.Writes s t k out)
    (u : Tape) (start : u.Agrees t) : ∃ v, m.Writes s u k v ∧ v.Agrees out := by
  induction h generalizing u with
  | @stop s t b he => exact ⟨u,.stop (by rw [start.readEq,he]),start⟩
  | @step s t s' c r k out he tail ih =>
    obtain ⟨v,hv,good⟩ := ih (u.move c r) (start.move c r)
    exact ⟨v,.step (by rw [start.readEq,he]) hv,good⟩

private theorem right_writes (a b : Machine) {s t k out} (h : b.Writes s t k out) :
    (a.thenRun b).Writes (rightState a b s) t k out := by
  induction h with
  | stop h => exact .stop (by rw [right_rule,h]; rfl)
  | step h tail ih => exact .step (by rw [right_rule,h]; rfl) ih

private theorem join_writes {a b : Machine} {s t k out} (h : a.Writes s t k out)
    {j v} (h₂ : b.Writes 0 out j v) :
    (a.thenRun b).Writes (leftState a b s) t (k+j) v := by
  induction h with
  | @stop s t b₁ h =>
    rw [Nat.zero_add]
    cases h₂ with
    | stop h₂ => exact .stop (by rw [left_rule,h,h₂]; rfl)
    | step h₂ tail => exact .step (by rw [left_rule,h,h₂]; rfl) (right_writes _ _ tail)
  | @step s t s' c r k out he tail ih =>
    rw [Nat.succ_add]
    exact .step (by rw [left_rule,he]) (ih h₂)

/-- Functional composition of two writers in the original binary model.
The machines share the tape. There is no copying or padding overhead at
handoff, and the output length bound follows from the first trajectory. -/
theorem PolynomialWriter.comp {A : Type} {p q r : A → Word}
    (first : PolynomialWriter p q) (second : PolynomialWriter q r) : PolynomialWriter p r := by
  obtain ⟨u,C,a,hu⟩ := first
  obtain ⟨v,D,b,hv⟩ := second
  refine ⟨u.thenRun v,C+D*(C+2)^b,a+(a+1)*b+1,fun x => ?_⟩
  obtain ⟨k,t,hk,ht,ha⟩ := hu x
  obtain ⟨j,z,hj,hz,hres⟩ := hv x
  obtain ⟨out,hout,heq⟩ := hz.agrees t ha
  have size : (q x).length ≤ (p x).length+1+k :=
    (length_le_span ha).trans (ht.span_le.trans (Nat.add_le_add_right (span_input _) _))
  have hjoin := join_writes ht hout
  have start : leftState u v 0 = 0 := Fin.ext (by simp [leftState])
  rw [start] at hjoin
  exact ⟨k+j,out,(Nat.add_le_add_left hj _).trans (combined_time _ _ _ _ _ _ _ hk size),hjoin,
    fun i => (heq.leftEq i).trans (hres.leftEq i),heq.readEq.trans hres.readEq,
    fun i => (heq.rightEq i).trans (hres.rightEq i)⟩

/-- The original higher-order compiler obligation follows from one concrete
writer for the specified syntax and bit encoding. -/
theorem compilerBound_of_writer
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    CompilerBound := by
  intro bound test dec
  exact binaryPolytime_precompose voxelsCode (fun f : BoundedFormula => formulaCode f.val)
    (fun s => ⟨Search.sentence s,bound s⟩) test writer dec

end IsohedralPolycube
