module

public import IsohedralPolycube.SweepMachine

@[expose] public section

namespace IsohedralPolycube.FiniteSweep

open TwoWay

abbrev SmallWord (K : ℕ) := {w : Word // w.length ≤ K}
private noncomputable instance (K : ℕ) : Fintype (SmallWord K) :=
  (List.finite_length_le Bool K).fintype

abbrev Program (Q : Type) (K : ℕ) := Q → Bool → Q × SmallWord K

def eval {Q K} (p : Program Q K) : Q → Word → Word
  | _,[] => []
  | q,b::bs =>
    let (s,w) := p q b
    w.val ++ eval p s bs

private def ticks {Q K} (p : Program Q K) : Q → Word → ℕ
  | _,[] => 0
  | q,b::bs =>
    let (s,w) := p q b
    2*w.val.length+1+ticks p s bs

private inductive Mode (Q B : Type) where
  | read (s : Q) | back (s : Q) (w : B) | flush (s : Q) (w : B)
  deriving Fintype

private def send {Q K} (q : Q) (w : SmallWord K) : Action (Mode Q (SmallWord K)) :=
  match w with
  | ⟨[],_⟩ => .go (.read q) true none
  | ⟨b::bs,h⟩ => .go (.back q ⟨bs,by simp only [List.length_cons] at h; omega⟩) true (some b)

private def machine {Q K} (p : Program Q K) : TwoWay.Program (Mode Q (SmallWord K))
  | .read _,none => .stop
  | .read q,some b => send (p q b).1 (p q b).2
  | .back q w,_ => .go (.flush q w) false none
  | .flush q w,_ => send q w

private theorem burst {Q K} (p : Program Q K) (q : Q) (xs : Word) (fit : xs.length ≤ K)
    (l r : Word) (b : Bool) (o : Word) (n : ℕ) (w : Word) (start : Mode Q (SmallWord K))
    (first : machine p start (some b) = send q ⟨xs,fit⟩)
    (cont : Run (machine p) (.read q) (b::l) r (o++xs) n w) :
    Run (machine p) start l (b::r) o (2*xs.length+1+n) w := by
  induction xs generalizing o start with
  | nil =>
    simpa [Nat.add_comm] using
      (Run.right (e := none) (p := machine p) first (by simpa using cont))
  | cons a xs ih =>
    have sm : xs.length ≤ K := by simp only [List.length_cons] at fit; omega
    let small : SmallWord K := ⟨xs,sm⟩
    have rest := ih sm (o++[a]) (.flush q small) rfl (by simpa [List.append_assoc] using cont)
    have back := Run.left (p := machine p) (q := Mode.back q small) (q' := .flush q small)
      (b := b) (e := none) (o := o++[a]) rfl (by simpa using rest)
    have h := Run.right (p := machine p) (q := start) (q' := .back q small) (b := b)
      (e := some a) (o := o) first back
    convert h using 1 <;> simp only [List.length_cons] <;> omega

private theorem execution {Q K} (p : Program Q K) (xs : Word) (q : Q) (l o : Word) :
    Run (machine p) (.read q) l xs o (ticks p q xs) (o++eval p q xs).reverse := by
  induction xs generalizing q l o with
  | nil => simpa [eval,ticks] using
      (Run.stop (p := machine p) (q := Mode.read q) (l := l) (o := o) rfl)
  | cons b bs ih =>
    obtain ⟨s,⟨data,sm⟩,eq⟩ : ∃ (s : Q) (w : SmallWord K), p q b = (s,w) :=
      ⟨(p q b).1,(p q b).2,rfl⟩
    have tail := ih s (b::l) (o++data)
    have h := burst p s data sm l bs b o (ticks p s bs) _ (.read q)
      (by simp [machine,eq]) tail
    simpa [eval,ticks,eq,List.append_assoc] using h

private theorem ticks_le {Q K} (p : Program Q K) (xs : Word) (q : Q) :
    ticks p q xs ≤ (2*K+1)*xs.length := by
  induction xs generalizing q with
  | nil => simp [ticks]
  | cons b bs ih =>
    have bound := (p q b).2.property
    have tail := ih (p q b).1
    simp only [ticks,List.length_cons,Nat.mul_succ]
    omega

/-- Compile any binary finite-state transducer with a fixed arbitrary
output bound per input bit. The same machine works on every input. -/
theorem writer {Q K} [Fintype Q] (p : Program Q K) (q : Q) :
    PolynomialWriter (id : Word → Word) (eval p q) := by
  classical
  have rev : PolynomialWriter (id : Word → Word) (fun w => (eval p q w).reverse) := by
    apply polynomialWriter_of_run (machine p) (.read q) _ _ (2*K+1) 1
    intro w
    refine ⟨ticks p q w,(ticks_le p w q).trans ?_,by simpa using execution p w q [] []⟩
    simp only [id_eq,pow_one]
    gcongr <;> omega
  apply rev.comp
  obtain ⟨m,C,d,h⟩ := SweepMachine.reverse_writer
  exact ⟨m,C,d,fun w => by simpa using h (eval p q w).reverse⟩

end IsohedralPolycube.FiniteSweep
