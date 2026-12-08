module

public import IsohedralPolycube.TwoWayTape

@[expose] public section

namespace IsohedralPolycube.BoundedLoop

open TwoWay

/-- A configuration step either returns to the loop or supplies the final
output. The first output bit tells the physical machine which action to take. -/
def packet {X : Type} (encode : X → Word) : Sum X Word → Word
  | .inl x => false :: encode x
  | .inr w => true :: w

/-- A successful execution of exactly n iterations. Every configuration
fed to the body has an encoded size within the indicated workspace bound. -/
inductive Path {X : Type} (encode : X → Word) (next : X → Sum X Word) (room : ℕ) :
    X → ℕ → Word → Prop where
  | done {x w} (space : (encode x).length ≤ room) (step : next x = .inr w) : Path encode next room x 1 w
  | more {x y n w} (space : (encode x).length ≤ room) (step : next x = .inl y)
      (tail : Path encode next room y n w) : Path encode next room x (n+1) w

private inductive Mode (m : Machine) where
  | work (s : Fin (m.n+1)) | finished
  deriving Fintype

/-- One copy of the body's control graph. At each body halt, blank the
flag and put the head on the first bit of the next configuration or output. -/
private def rule (m : Machine) : Rule (Mode m)
  | .work q,x =>
    match m.rule q x with
    | .step q' b d => some (.work q',b,d)
    | .halt _ => match x with
      | some false => some (.work 0,none,true)
      | some true => some (.finished,none,true)
      | none => none
  | .finished,_ => none

private theorem trans {a b c : Tape} (p : a.Agrees b) (q : b.Agrees c) : a.Agrees c :=
  ⟨fun i => (p.leftEq i).trans (q.leftEq i),p.readEq.trans q.readEq,
    fun i => (p.rightEq i).trans (q.rightEq i)⟩

private theorem refl (a : Tape) : a.Agrees a := ⟨fun _ => rfl,rfl,fun _ => rfl⟩

private theorem dropFlag (b : Bool) (w : Word) :
    ((Tape.input (b::w)).move none true).Agrees (.input w) := by
  constructor
  · intro i
    cases i <;> simp [Tape.input,Tape.move]
  · cases w <;> rfl
  · intro i
    cases w <;> rfl

/-- Lift an entire body trajectory, including when its physical starting
tape has extra blank padding left behind by preceding iterations. -/
private theorem body {m : Machine} {s t k out} (hw : m.Writes s t k out)
    (t' : Tape) (start : t'.Agrees t) :
    ∃ q v bit, Steps (rule m) (.work s) t' k (.work q) v ∧
      v.Agrees out ∧ m.rule q v.here = .halt bit := by
  induction hw generalizing t' with
  | @stop s t ans h =>
    exact ⟨s,t',ans,.refl _ _,start,by rw [start.readEq,h]⟩
  | @step s t s' c r k out h tail ih =>
    obtain ⟨q,v,b,rest,eq,done⟩ := ih (t'.move c r) (start.move c r)
    exact ⟨q,v,b,.next (by simp [rule,start.readEq,h]) rest,eq,done⟩

private theorem iteration {X} {encode : X → Word} {next : X → Sum X Word}
    {x n w room} (path : Path encode next room x n w)
    (m : Machine) (C d : ℕ) (run : ∀ x, ∃ k t, k ≤ C*((encode x).length+1)^d ∧
      m.Writes 0 (.input (encode x)) k t ∧ t.Agrees (.input (packet encode (next x))))
    (t : Tape) (agree : t.Agrees (.input (encode x))) :
    ∃ j ≤ n*(C*(room+1)^d+1), ∃ v,
      Steps (rule m) (.work 0) t j .finished v ∧ v.Agrees (.input w) := by
  induction path generalizing t with
  | @done x w size step =>
    obtain ⟨k,u,hk,h,good⟩ := run x
    obtain ⟨q,v,b,path,eq,halt⟩ := body h t agree
    rw [step] at good
    have read : v.here = some true := (trans eq good).readEq
    have haltTrue := halt
    rw [read] at haltTrue
    have endstep : Steps (rule m) (.work q) v 1 .finished (v.move none true) :=
      Steps.one (by simp only [rule, read, haltTrue])
    refine ⟨k+1,?_,v.move none true,path.append endstep,?_⟩
    · simpa using Nat.add_le_add_right
        (hk.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : (encode x).length+1≤room+1) d))) 1
    · exact trans ((trans eq good).move none true) (dropFlag true w)
  | @more x y n w size step tail ih =>
    obtain ⟨k,u,hk,h,good⟩ := run x
    obtain ⟨q,v,b,path,eq,halt⟩ := body h t agree
    rw [step] at good
    have read : v.here = some false := (trans eq good).readEq
    have haltFalse := halt
    rw [read] at haltFalse
    have restart : Steps (rule m) (.work q) v 1 (.work 0) (v.move none true) :=
      Steps.one (by simp only [rule, read, haltFalse])
    have anew := trans ((trans eq good).move none true) (dropFlag false (encode y))
    obtain ⟨j,hj,z,hz,hout⟩ := ih (v.move none true) anew
    refine ⟨(k+1)+j,?_,z,(path.append restart).append hz,hout⟩
    have hp := hk.trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (by omega : (encode x).length+1≤room+1) d))
    rw [Nat.succ_mul]
    omega

private theorem clock (L n C d T a R b : ℕ) (bound : n ≤ T*(L+1)^a) :
    n*(C*(R*(L+1)^b+1)^d+1) ≤ (T*(C*(R+1)^d+1))*(L+1)^(a+b*d) := by
  let x := L+1
  have hb : 1 ≤ x^b := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hx : 1 ≤ x^(b*d) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have sz : R*x^b+1 ≤ (R+1)*x^b := by nlinarith
  have pow := Nat.pow_le_pow_left sz d
  rw [mul_pow,← pow_mul] at pow
  have work := Nat.mul_le_mul_left C pow
  have per : C*(R*x^b+1)^d+1 ≤ (C*(R+1)^d+1)*x^(b*d) := by nlinarith
  calc
    _ ≤ (T*x^a)*((C*(R+1)^d+1)*x^(b*d)) := Nat.mul_le_mul bound per
    _ = _ := by change _ = (T*(C*(R+1)^d+1))*x^(a+b*d); rw [pow_add]; ring

/-- A uniform binary single-tape writer can be used as the body of a
bounded loop. The returned machine contains one copy of the body. Its
total clock includes every handoff and the removal of every flag. -/
theorem polynomialWriter_of_path {A X : Type} (encode : X → Word) (next : X → Sum X Word)
    (start : A → X) (out : A → Word) (T a R b : ℕ)
    (writer : PolynomialWriter encode (fun x => packet encode (next x)))
    (trace : ∀ v, ∃ n ≤ T*((encode (start v)).length+1)^a,
      Path encode next (R*((encode (start v)).length+1)^b) (start v) n (out v)) :
    PolynomialWriter (fun v => encode (start v)) out := by
  classical
  obtain ⟨m,C,d,hw⟩ := writer
  refine ⟨concrete (rule m) (.work 0),T*(C*(R+1)^d+1),a+b*d,fun v => ?_⟩
  obtain ⟨n,hn,trace⟩ := trace v
  obtain ⟨j,hj,z,hz,agree⟩ := iteration trace m C d hw _ (refl _)
  obtain ⟨u,hu,eu⟩ := lower (rule m) (.work 0) hz rfl 0 rfl _ (refl _)
  exact ⟨j,u,hj.trans (clock _ _ _ _ _ _ _ _ hn),hu,trans eu agree⟩

end IsohedralPolycube.BoundedLoop
