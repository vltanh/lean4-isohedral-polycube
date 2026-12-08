module

public import IsohedralPolycube.BoundedLoop

@[expose] public section

namespace IsohedralPolycube.SweepMachine

open TwoWay

/-- At one input bit, change the finite control and emit zero, one, or
two bits. This permits growth of an encoded work area during iteration. -/
structure Edit (Q : Type) where
  state : Q
  first : Option Bool
  second : Option Bool

abbrev Program (Q : Type) := Q → Bool → Edit Q

def sweep {Q : Type} (p : Program Q) : Q → Word → Word
  | _,[] => []
  | q,b::bs =>
    let a := p q b
    a.first.toList ++ a.second.toList ++ sweep p a.state bs

private inductive Mode (Q : Type) where
  | read (q : Q)
  | bounce (q : Q) (e : Option Bool)
  | write (q : Q) (e : Option Bool)
  deriving Fintype

/-- After the first emission, bounce left from the succeeding input cell
and then pass right again to emit the second bit. This works at the
right boundary, so the last source symbol also has two output slots. -/
private def machine {Q} (p : Program Q) : TwoWay.Program (Mode Q)
  | .read _,none => .stop
  | .read q,some b =>
    let a := p q b
    .go (.bounce a.state a.second) true a.first
  | .bounce q e,_ => .go (.write q e) false none
  | .write q e,_ => .go (.read q) true e

private theorem execution {Q} (p : Program Q) (bs : Word) (q : Q) (l o : Word) :
    Run (machine p) (.read q) l bs o (3*bs.length) (o ++ sweep p q bs).reverse := by
  induction bs generalizing q l o with
  | nil =>
    simpa [sweep] using (Run.stop (p := machine p) (q := Mode.read q) (l := l) (o := o) rfl)
  | cons b bs ih =>
    let a := p q b
    let u := o++a.first.toList
    have tail := ih a.state (b::l) (u++a.second.toList)
    have e := Run.right (p := machine p) (q := Mode.write a.state a.second)
      (q' := .read a.state) (b := b) (e := a.second) (o := u) rfl tail
    have back := Run.left (p := machine p) (q := Mode.bounce a.state a.second)
      (q' := .write a.state a.second) (l := l) (r := bs) (b := b) (e := none) (o := u) rfl
      (by simpa using e)
    have f := Run.right (p := machine p) (q := Mode.read q) (q' := .bounce a.state a.second)
      (b := b) (e := a.first) (o := o) rfl back
    simpa [sweep,u,a,List.append_assoc,Nat.mul_succ] using f

private theorem reversed {Q} [Fintype Q] (p : Program Q) (q : Q) :
    PolynomialWriter id (fun w => (sweep p q w).reverse) := by
  apply polynomialWriter_of_run (machine p) (.read q) _ _ 3 1
  intro w
  exact ⟨3*w.length,by simp <;> omega,by simpa using execution p w q [] []⟩

private def copyBit : Program Unit := fun _ b => ⟨(),some b,none⟩

private theorem copyWord (w : Word) : sweep copyBit () w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [sweep,copyBit,ih]

theorem reverse_writer : PolynomialWriter (id : Word → Word) List.reverse := by
  simpa only [copyWord] using reversed copyBit ()

/-- An actual single-tape machine computes any fixed two-emission sweep
in normal output order, uniformly on all binary strings. -/
theorem sweep_writer {Q} [Fintype Q] (p : Program Q) (q : Q) :
    PolynomialWriter (id : Word → Word) (sweep p q) := by
  have rev : PolynomialWriter (fun w => (sweep p q w).reverse) (sweep p q) := by
    obtain ⟨m,C,d,h⟩ := reverse_writer
    refine ⟨m,C,d,fun w => ?_⟩
    simpa using h (sweep p q w).reverse
  exact (reversed p q).comp rev

/-- Execute a bounded configuration program whose body is a concrete
finite-state string update. Only its ordinary configuration trace and
workspace bounds are required, with no native writer hypothesis. -/
theorem bounded_program {A X Q : Type} [Fintype Q] (p : Program Q) (q : Q)
    (encode : X → Word) (next : X → Sum X Word)
    (initial : A → X) (out : A → Word) (T a R b : ℕ)
    (instruction : ∀ x, sweep p q (encode x) = BoundedLoop.packet encode (next x))
    (trace : ∀ v, ∃ n ≤ T*((encode (initial v)).length+1)^a,
      BoundedLoop.Path encode next (R*((encode (initial v)).length+1)^b) (initial v) n (out v)) :
    PolynomialWriter (fun v => encode (initial v)) out := by
  apply BoundedLoop.polynomialWriter_of_path encode next initial out T a R b _ trace
  obtain ⟨m,C,d,h⟩ := sweep_writer p q
  refine ⟨m,C,d,fun x => ?_⟩
  simpa only [id_eq,instruction] using h (encode x)

end IsohedralPolycube.SweepMachine
