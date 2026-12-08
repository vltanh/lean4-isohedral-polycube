module

public import IsohedralPolycube.GroundInterpreter
public import IsohedralPolycube.StackScope
public import IsohedralPolycube.TapeFraming

@[expose] public section
noncomputable section
open scoped Classical

namespace IsohedralPolycube.GroundLoop
open Search Search.Projection.Parametric NativeSyntax GroundInterpreter SymbolSweep
open StackClock StackProgram

private abbrev Reg (R : Type) := Option R
private abbrev Cell (A : Type) := Sum Token A

/-- Numeric and Boolean microinstructions have access to their existing
registers, while the unread prefix belongs to a separate input register. -/
private def core (R A : Type) : Scope R A (Reg R) (Cell A) where
  reg := some
  fromReg := id
  reg_ok := fun _ => rfl
  reg_inv := fun _ _ h => h.symm
  glyph := Sum.inr
  fromGlyph := Sum.elim (fun _ => none) some
  glyph_ok := fun _ => rfl

private def input (w : List Token) : Stacks (Reg R) (Cell A)
  | none => w.map .inl
  | some _ => []

private def state (store : State → Stacks R A) (w : List Token) (s : State) :=
  (core R A).install (store s) (input w)

private def values [Fintype R] : List R := Finset.univ.toList
private def regs (R : Type) [Fintype R] : List (Reg R) := none :: (values (R:=R)).map some

private theorem covers [Fintype R] (r : Reg R) : r∈regs R := by
  cases r <;> simp [regs,values]

private def tokenAt (h : Heads (Reg R) (Cell A)) := (h none).bind (Sum.elim some (fun _ => none))

private def pop : Cmd (Reg R) (Cell A) := .edit fun _ r =>
  match r with | none => ⟨true,[]⟩ | some _ => ⟨false,[]⟩

private theorem pop_run (store : State→Stacks R A) (t : Token) (ts : List Token) (s : State) :
    Exec pop (state store (t::ts) s) 1 (state store ts s) := by
  convert Exec.edit _ (state store (t::ts) s) using 1
  funext r; cases r <;> rfl

private def dispatch (f : Token→Cmd (Reg R) (Cell A)) : List Token → Cmd (Reg R) (Cell A)
  | [] => .skip
  | t::ts => .when (fun h => decide (tokenAt h=some t)) (f t) (dispatch f ts)

private theorem dispatch_run (f : Token→Cmd (Reg R) (Cell A)) (xs : List Token) (t : Token)
    (s u : Stacks (Reg R) (Cell A)) (n : ℕ) (sel : tokenAt (heads s)=some t)
    (h : Exec (f t) s n u) (mem : t∈xs) :
    ∃ k≤n+xs.length,Exec (dispatch f xs) s k u := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    by_cases e : t=a
    · subst a
      exact ⟨n+1,by simp <;> omega,Exec.whenTrue (by simp [sel]) h⟩
    · obtain ⟨k,hk,tail⟩ := ih (by simpa [e] using mem)
      exact ⟨k+1,by simpa [Nat.add_assoc] using Nat.succ_le_succ hk,
        Exec.whenFalse (by simp [sel,e]) tail⟩

private def tokens : List Token := values
private def act (op : Token→Cmd R A) (t : Token) :=
  Cmd.seq ((core R A).lift (op t)) pop

private def interpreter (op : Token→Cmd R A) : Cmd (Reg R) (Cell A) :=
  .loop (fun h => (h none).isSome) (dispatch (act op) tokens)

/-- The declining input length pays for one dispatch and the per-token
arithmetic clock. Intermediate stack widths grow by at most three per token. -/
private theorem loop_run (store : State→Stacks R A) (op : Token→Cmd R A) (K D : ℕ)
    (micro : ∀ t s,∃ n≤K*(mass s+1)^D, Exec (op t) (store s) n (store (step t s)))
    (ts : List Token) (s : State) :
    ∃ n≤ts.length*(K*(mass s+3*ts.length+1)^D+tokens.length+4),
      Exec (interpreter op) (state store ts s) n
        (state store [] (ts.foldl (fun u t => step t u) s)) := by
  induction ts generalizing s with
  | nil => exact ⟨0,by simp,Exec.loopFalse rfl⟩
  | cons t ts ih =>
    let u := step t s
    obtain ⟨m,hm,one⟩ := micro t s
    have first : Exec (act op t) (state store (t::ts) s) (m+1+1) (state store ts u) :=
      ((core R A).run one (input (t::ts))).seq (pop_run store t ts u)
    obtain ⟨a,ha,selected⟩ := dispatch_run (act op) tokens t _ _ _ rfl first
      (by simp [tokens,values])
    obtain ⟨b,hb,rest⟩ := ih u
    let N := mass s+3*(t::ts).length+1
    let B := K*N^D+tokens.length+4
    have ssmall : mass s+1≤N := by dsimp [N]; omega
    have usmall : mass u+3*ts.length+1≤N := by
      have := step_mass t s
      dsimp [N,u]; simp only [List.length_cons]; omega
    have mc := hm.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left ssmall D))
    have hb' : b≤ts.length*B := hb.trans (Nat.mul_le_mul_left _ (by
      dsimp [B]; have := Nat.mul_le_mul_left K (Nat.pow_le_pow_left usmall D); omega))
    have ha' : a+2≤B := by dsimp [B]; omega
    refine ⟨a+2+b,?_,Exec.loopTrue rfl selected rest⟩
    change a+2+b≤(ts.length+1)*B
    rw [Nat.succ_mul]; omega

private def init (p : Cmd (Reg R) (Cell A)) (store : State→Stacks R A) (xs : List Token) :
    Config (PC p) (Reg R) (Cell A) := ⟨entry p,state store xs.reverse empty⟩

private theorem init_writer [Fintype R] [Fintype A] (p : Cmd (Reg R) (Cell A))
    (store : State→Stacks R A) :
    PolynomialWriter (encode : List Token→Word) (fun xs => code (regs R) (init p store xs)) := by
  let Z := StackClock.Cell (PC p) (Reg R) (Cell A)
  let data : Token→Z := fun t => .data none (.inl t)
  let front : List Z := [.pc (entry p),.bank none]
  let back : List Z := (values (R:=R)).flatMap
    (fun r => block (some r) ((store empty r).map (Sum.inr (α:=Token))))
  let g : SymbolSweep.Program Unit Token := fun _ t => ((),glyph (data t))
  have eq (xs : List Token) : eval g () xs=encode (xs.map data) := by
    induction xs with
    | nil => rfl
    | cons t ts ih => simpa [g,eval,encode] using congrArg (glyph (data t)++·) ih
  have copy : PolynomialWriter (encode : List Token→Word) (fun xs => encode (xs.map data)) := by
    simpa only [funext eq] using SymbolSweep.writer g ()
  have first := (reverse_letters (A:=Token)).comp (copy.pull (fun xs : List Token => xs.reverse))
  have last := (TapeFraming.frame_writer (encode front) (encode back)).pull
    (fun xs : List Token => encode (xs.reverse.map data))
  have shape (xs : List Token) : raw (regs R) (init p store xs)=front++xs.reverse.map data++back := by
    simp [regs,init,state,core,Scope.install,input,raw,block,front,back,data,List.flatMap_map,
      List.map_map,Function.comp_def,List.append_assoc]
  simpa only [code,shape,encode,List.flatMap_append] using first.comp last

private theorem clock (m L K D W : ℕ) (hm : m+1≤L) :
    m*(K*(3*m+1)^D+W)≤(K*3^D+W)*L^(D+1) := by
  have positive : 0<L := by omega
  have base : 3*m+1≤3*L := by omega
  have c := Nat.mul_le_mul_left K (Nat.pow_le_pow_left base D)
  have w : W≤W*L^D := Nat.le_mul_of_pos_right _ (Nat.one_le_pow D L positive)
  calc
    _ ≤ L*((K*3^D+W)*L^D) := Nat.mul_le_mul (by omega) (by
      rw [Nat.add_mul,Nat.mul_assoc]; rw [mul_pow] at c; omega)
    _ = _ := by rw [pow_succ]; ring

/-- Lift a fixed microprogram for each arithmetic/Boolean token to a binary
polynomial writer for the truth value. The only assumptions are execution
and its clock on the concrete register encoding of interpreter states. -/
theorem writer [Fintype R] [Fintype A] (store : State→Stacks R A) (read : Heads R A→Bool)
    (result : ∀ b,read (heads (store ⟨[],[],[b]⟩))=b)
    (op : Token→Cmd R A) (K D : ℕ)
    (micro : ∀ t s, ∃ n≤K*(mass s+1)^D, Exec (op t) (store s) n (store (step t s))) :
    PolynomialWriter (fun f : Formula => encode (form f)) (fun f => [rationalTest f]) := by
  let p := interpreter op
  let finish := fun h : Heads (Reg R) (Cell A) => [read ((core R A).read h)]
  let inputState := fun f : Formula => state store (form f).reverse empty
  apply ((init_writer p store).pull form).comp
  apply StackProgram.writer (regs R) covers p finish inputState _ (K*3^D+(tokens.length+4)) (D+1)
  intro f
  let xs := form f
  obtain ⟨n,hn,tr⟩ := loop_run store op K D micro xs.reverse empty
  let endState : State := ⟨[],[],[rationalTest f]⟩
  have finalState : xs.reverse.foldl (fun u t => step t u) empty=endState := by
    simpa [xs,empty,run,endState] using form_run f [] []
  rw [finalState] at tr
  refine ⟨n,state store [] endState,?_,tr,?_⟩
  · have size : xs.length+1≤(raw (regs R) (init p store xs)).length+1 := by
      simp [regs,init,state,core,Scope.install,input,raw,block] <;> omega
    have bound := clock xs.length ((raw (regs R) (init p store xs)).length+1)
        K D (tokens.length+4) size
    apply le_trans _ bound
    simpa [empty,mass,Nat.add_assoc] using hn
  · change [read ((core R A).read (heads ((core R A).install (store endState) (input []))))]=_
    rw [Scope.read_ok,result]

end IsohedralPolycube.GroundLoop
