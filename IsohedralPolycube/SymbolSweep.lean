module

public import IsohedralPolycube.FiniteSweep

@[expose] public section

namespace IsohedralPolycube.SymbolSweep

/-- A finite alphabet has a self-delimiting binary representation. The
choice of state and symbol numbering is fixed independently of the input. -/
noncomputable def glyph {A : Type} [Fintype A] (a : A) : Word :=
  List.replicate ((Fintype.equivFin A) a).val true ++ [false]

noncomputable def encode {A : Type} [Fintype A] (as : List A) : Word := as.flatMap glyph

abbrev Program (Q A : Type) := Q → A → Q × Word

def eval {Q A} (p : Program Q A) : Q → List A → Word
  | _,[] => []
  | q,a::as => (p q a).2 ++ eval p (p q a).1 as

private noncomputable def bound {Q A} [Fintype Q] [Fintype A] (p : Program Q A) :=
  Finset.univ.sup (fun z : Q × A => (p z.1 z.2).2.length)

private theorem fits {Q A} [Fintype Q] [Fintype A] (p : Program Q A) (q : Q) (a : A) :
    (p q a).2.length ≤ bound p := by
  classical
  exact Finset.le_sup (f := fun z : Q × A => (p z.1 z.2).2.length) (Finset.mem_univ (q,a))

private abbrev Mode (Q A : Type) [Fintype A] := Q × Fin (Fintype.card A+1)

private noncomputable def machine {Q A} [Fintype Q] [Fintype A] (p : Program Q A) :
    FiniteSweep.Program (Mode Q A) (bound p) := fun (q,i) b =>
  if b then
    ((q,⟨min (i.val+1) (Fintype.card A),by omega⟩),⟨[],Nat.zero_le _⟩)
  else if h : i.val<Fintype.card A then
    let a := (Fintype.equivFin A).symm ⟨i.val,h⟩
    (((p q a).1,0),⟨(p q a).2,fits p q a⟩)
  else ((q,0),⟨[],Nat.zero_le _⟩)

private theorem count {Q A} [Fintype Q] [Fintype A] (p : Program Q A) (q : Q) (r : Word)
    (i n : ℕ) (hi : i+n ≤ Fintype.card A) :
    FiniteSweep.eval (machine p) (q,⟨i,by omega⟩) (List.replicate n true ++ r) =
    FiniteSweep.eval (machine p) (q,⟨i+n,by omega⟩) r := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hmin : min (i+1) (Fintype.card A) = i+1 := Nat.min_eq_left (by omega)
    simp only [List.replicate_succ, List.cons_append, FiniteSweep.eval, machine, ite_true,
      hmin, List.nil_append]
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih (i+1) (by omega)

private theorem computes {Q A} [Fintype Q] [Fintype A] (p : Program Q A) (as : List A) (q : Q) :
    FiniteSweep.eval (machine p) (q,0) (encode as) = eval p q as := by
  induction as generalizing q with
  | nil => rfl
  | cons a as ih =>
    let i := (Fintype.equivFin A) a
    have split : encode (a::as) = List.replicate i.val true ++ false :: encode as := by
      simp [encode,glyph,i,List.flatMap_cons,List.append_assoc]
    rw [split]
    have pass := count p q (false::encode as) 0 i.val (by simp [i.isLt.le])
    simp only [Nat.zero_add] at pass
    have start : (0 : Fin (Fintype.card A+1)) = ⟨0, Nat.succ_pos _⟩ := by
      apply Fin.ext
      simp
    rw [start, pass]
    simp [FiniteSweep.eval,machine,i,i.isLt,eval,ih]

/-- The output burst per symbol can be any finite word depending on the
finite control and current letter. Its bound is derived from the table. -/
theorem writer {Q A : Type} [Fintype Q] [Fintype A] (p : Program Q A) (q : Q) :
    PolynomialWriter (encode : List A → Word) (eval p q) := by
  obtain ⟨m,C,d,h⟩ := FiniteSweep.writer (machine p) (q,0)
  exact ⟨m,C,d,fun w => by simpa [computes] using h (encode w)⟩

/-- State-threaded concatenation of output words over a second alphabet. -/
def mapState {Q A B} (p : Q → A → Q × List B) : Q → List A → List B
  | _,[] => []
  | q,a::as => (p q a).2 ++ mapState p (p q a).1 as

/-- A symbol transduction can write an encoded word over another finite
alphabet on the same physical binary tape. -/
theorem letters_writer {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B]
    (p : Q → A → Q × List B) (q : Q) :
    PolynomialWriter (encode : List A → Word) (fun xs => encode (mapState p q xs)) := by
  let f : Program Q A := fun s a => ((p s a).1,encode (p s a).2)
  have good (xs : List A) (s : Q) : eval f s xs = encode (mapState p s xs) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      change encode (p s x).2 ++ eval f (p s x).1 xs =
        encode ((p s x).2 ++ mapState p (p s x).1 xs)
      rw [ih]
      exact (List.flatMap_append ..).symm
  obtain ⟨m,C,d,h⟩ := writer f q
  exact ⟨m,C,d,fun xs => by simpa only [good] using h xs⟩

theorem reverse_letters {A : Type} [Fintype A] :
    PolynomialWriter (encode : List A → Word) (fun xs => encode xs.reverse) := by
  let p : Program Unit A := fun _ a => ((),(glyph a).reverse)
  have good (xs : List A) : eval p () xs = (encode xs.reverse).reverse := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [eval,p,ih,List.reverse_cons,encode,List.flatMap_append,List.reverse_append]
  have first : PolynomialWriter (encode : List A → Word) (fun xs => (encode xs.reverse).reverse) := by
    obtain ⟨m,C,d,h⟩ := writer p ()
    exact ⟨m,C,d,fun xs => by simpa only [good] using h xs⟩
  apply first.comp
  obtain ⟨m,C,d,h⟩ := SweepMachine.reverse_writer
  exact ⟨m,C,d,fun xs => by simpa using h (encode xs.reverse).reverse⟩

/-- Annotate each letter by the finite-state value of the suffix strictly
to its right. Position-dependent guards can read these values. -/
def suffixes {A R} (step : A → R → R) (endState : R) : List A → List (A × R)
  | [] => []
  | a::xs => (a,xs.foldr step endState) :: suffixes step endState xs

theorem suffix_writer {A R : Type} [Fintype A] [Fintype R] (step : A → R → R) (r : R) :
    PolynomialWriter (encode : List A → Word) (fun xs => encode (suffixes step r xs)) := by
  let tag := fun (s : R) (a : A) => (step a s,[(a,s)])
  have append (xs ys : List A) (s : R) :
      mapState tag s (xs++ys) =
        mapState tag s xs ++ mapState tag (xs.foldl (fun s a => step a s) s) ys := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => simp [mapState,tag,ih]
  have good (xs : List A) : (mapState tag r xs.reverse).reverse = suffixes step r xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp [List.reverse_cons,append,mapState,tag,List.reverse_append,ih,suffixes,List.foldl_reverse]
  apply (reverse_letters (A := A)).comp
  have scan : PolynomialWriter (fun xs : List A => encode xs.reverse)
      (fun xs => encode (mapState tag r xs.reverse)) := by
    obtain ⟨m,C,d,h⟩ := letters_writer tag r
    exact ⟨m,C,d,fun xs => h xs.reverse⟩
  apply scan.comp
  obtain ⟨m,C,d,h⟩ := reverse_letters (A := A × R)
  exact ⟨m,C,d,fun xs => by simpa only [good] using h (mapState tag r xs.reverse)⟩

/-- A finite-state machine reading both prefix and suffix information can
emit an arbitrary fixed burst for each position. Its proof constructs a
native writer by two annotations and a forward sweep. -/
theorem bidirectional_writer {A Q R : Type} [Fintype A] [Fintype Q] [Fintype R]
    (right : A → R → R) (r : R) (p : Program Q (A × R)) (q : Q) :
    PolynomialWriter (encode : List A → Word) (fun xs => eval p q (suffixes right r xs)) := by
  apply (suffix_writer right r).comp
  obtain ⟨m,C,d,h⟩ := writer p q
  exact ⟨m,C,d,fun xs => h (suffixes right r xs)⟩

end IsohedralPolycube.SymbolSweep

namespace IsohedralPolycube.MarkedCopies

open SymbolSweep

theorem glyph_budget {A : Type} [Fintype A] (xs : List A) :
    xs.length ≤ (encode xs).length ∧ (encode xs).length ≤ Fintype.card A*xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    have ha := ((Fintype.equivFin A) a).isLt
    change _ ≤ (glyph a ++ encode xs).length ∧ (glyph a ++ encode xs).length ≤ _
    simp only [glyph,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.mul_succ]
    omega

end IsohedralPolycube.MarkedCopies
