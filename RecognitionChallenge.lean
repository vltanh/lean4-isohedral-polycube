module

public import Mathlib

@[expose] public section

/-!
# Conditional polynomial-time recognition of isohedral polycubes

The input is a list of distinct integer cells of a face-connected polycube. The
target charges steps of a binary single-tape Turing machine on a prefix encoding.
Both statements have explicit hypotheses. Three concern extraction of bounded
crystallographic data and the meaning of the generated real formula. The final
statement also assumes a bounded real decision procedure and a compiler bound.
The definitions below fix the search, encoding, and machine in those hypotheses.
-/
noncomputable section

namespace IsohedralPolycube

abbrev Axis := Fin 3
abbrev V := EuclideanSpace ℝ Axis
abbrev Z3 := Axis → ℤ
abbrev Rigid := V ≃ᵢ V

def cube (c : Z3) : Set V := {x | ∀ k, |x k - (c k : ℝ)| ≤ 1/2}

def centre (s : Finset Z3) : V := WithLp.toLp 2
  (fun k => (∑ c ∈ s, (c k : ℝ)) / (s.card : ℝ))

def shape (s : Finset Z3) : Set V := {x | ∃ c ∈ s, x + centre s ∈ cube c}

def adjacent (a b : Z3) : Prop := ∃ k : Axis,
  |a k - b k| = 1 ∧ ∀ j, j ≠ k → a j = b j

structure Polycube where
  cells : Finset Z3
  nonempty : cells.Nonempty
  connected : ∀ a b : {z // z ∈ cells},
    Relation.ReflTransGen (fun x y : {z // z ∈ cells} => adjacent x.1 y.1) a b

def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)

def slide (v : V) : Rigid := IsometryEquiv.addRight v

def translate (v : V) (T : Set V) : Set V := slide v '' T

def zvec (z : Z3) : V := WithLp.toLp 2 (fun k => (z k : ℝ))

structure Frame (q : ℕ) where
  basis : V ≃ₗ[ℝ] V
  move : Fin q → Rigid
  base : Fin q
  base_move : move base = IsometryEquiv.refl V

namespace Frame
variable {q : ℕ} (F : Frame q)

def shift (z : Z3) := F.basis (zvec z)

def cell : Set V := {x | ∀ k, 0 ≤ (F.basis.symm x) k ∧ (F.basis.symm x) k < 1}

def rep (P : Set V) (i : Fin q) := F.move i '' P

def tile (P : Set V) (j : Fin q × Z3) := translate (F.shift j.2) (F.rep P j.1)

def Small (n : ℕ) (z : Z3) : Prop := ∀ k, |(z k : ℝ)| ≤ 200000 * (n : ℝ)

structure Bounds (P : Set V) (n : ℕ) : Prop where
  rep_bound : ∀ i x, x ∈ F.rep P i → ∀ k, |x k| ≤ 2002 * (n : ℝ)
  cell_bound : ∀ x ∈ F.cell, ∀ k, |x k| ≤ 2000 * (n : ℝ)
  inverse_bound : ∀ z : Z3, ∀ r : ℝ, (∀ k, |F.shift z k| ≤ r) →
    ∀ k, |(z k : ℝ)| ≤ 30*r

structure ActionTable (P : Set V) where
  perm : Fin q → Equiv.Perm (Fin q)
  linear : Fin q → Z3 ≃+ Z3
  correction : Fin q → Fin q → Z3
  base_index : ∀ i, perm i F.base = i
  base_correction : ∀ i, correction i F.base = 0
  transport : ∀ i x z, F.move i (x + F.shift z) = F.move i x + F.shift (linear i z)
  rep_image : ∀ i j, F.move i '' F.rep P j =
    translate (F.shift (correction i j)) (F.rep P (perm i j))

structure LocalChecks (P : Set V) (n : ℕ) : Prop where
  cover : ∀ y ∈ F.cell, ∃ i z, Small n z ∧ y ∈ F.tile P (i,z)
  pack : ∀ i j z, Small n z → (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j,z)))

end Frame
end IsohedralPolycube

namespace IsohedralPolycube
namespace Search

inductive Term where
  | var (i : ℕ) | const (c : ℚ) | add (a b : Term) | mul (a b : Term)
  deriving Repr
inductive Formula where
  | bot | eq (a b : Term) | le (a b : Term) | neg (f : Formula)
  | conj (f g : Formula) | disj (f g : Formula) | ex (i : ℕ) (f : Formula)
  deriving Repr

namespace Term
noncomputable def val (v : ℕ → ℝ) : Term → ℝ
  | .var i => v i | .const c => c | .add a b => val v a + val v b
  | .mul a b => val v a * val v b
end Term

def Formula.TrueAt (v : ℕ → ℝ) : Formula → Prop
  | .bot => False | .eq a b => a.val v = b.val v | .le a b => a.val v ≤ b.val v
  | .neg f => ¬ f.TrueAt v | .conj f g => f.TrueAt v ∧ g.TrueAt v
  | .disj f g => f.TrueAt v ∨ g.TrueAt v | .ex i f => ∃ r : ℝ, f.TrueAt (Function.update v i r)

def allF {α} (xs : List α) (p : α → Formula) := xs.foldr (fun x f => .conj (p x) f) (.neg .bot)
def anyF {α} (xs : List α) (p : α → Formula) := xs.foldr (fun x f => .disj (p x) f) .bot
def both := Formula.conj
def implies (a b : Formula) := Formula.disj (.neg a) b
def iffF (a b : Formula) := both (implies a b) (implies b a)
def ltF (a b : Term) := Formula.neg (.le b a)
def sub (a b : Term) := Term.add a (.mul (.const (-1)) b)

abbrev Vec := Axis → Term
abbrev Mat := Axis → Axis → Term
def axes : List Axis := [0,1,2]
def sum3 (v : Vec) := Term.add (v 0) (.add (v 1) (v 2))
def dot (u v : Vec) := sum3 fun k => .mul (u k) (v k)
def subV (u v : Vec) : Vec := fun k => sub (u k) (v k)
def act (a : Mat) (x : Vec) : Vec := fun k => dot (a k) x
def tr (a : Mat) : Mat := fun i j => a j i
def eqV (u v : Vec) := allF axes fun k => .eq (u k) (v k)
def eqId (a b : Mat) := allF axes fun i => allF axes fun j =>
  .eq (dot (a i) (tr b j)) (.const (if i = j then 1 else 0))
def zeroV : Vec := fun _ => .const 0
def matAt (k : ℕ) : Mat := fun i j => .var (k+3*i.val+j.val)
def vecAt (k : ℕ) : Vec := fun i => .var (k+i.val)
def integerV (z : Z3) : Vec := fun i => .const (z i)
def allPoint (base : ℕ) (f : Formula) := Formula.neg
  (((List.range 3).map (base+·)).foldr Formula.ex (.neg f))
def frobenius (a : Mat) (r : ℚ) := Formula.le
  (sum3 fun i => dot (a i) (a i)) (.const (r*r))

def boundedIntegers (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun j => (j : ℤ)-(m : ℤ)

def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

def centroidCoordinate (s : List Z3) (j : Axis) : ℚ :=
  ((s.map (fun z => (z j : ℚ))).sum) / (s.length : ℚ)

def member (s : List Z3) (openCube : Bool) (x : Vec) :=
  anyF s fun z => allF axes fun j =>
    let y := Term.add (x j) (.const (centroidCoordinate s j - (z j : ℚ)))
    if openCube then both (ltF (.const (-1/2)) y) (ltF y (.const (1/2)))
    else both (.le (.const (-1/2)) y) (.le y (.const (1/2)))

def det3 (a : Mat) : Term :=
  let minor (i j : Axis) := sub (.mul (a 1 i) (a 2 j)) (.mul (a 1 j) (a 2 i))
  .add (sub (.mul (a 0 0) (minor 1 2)) (.mul (a 0 1) (minor 0 2))) (.mul (a 0 2) (minor 0 1))

def basisVars := matAt 0
def inverseVars := matAt 9
def rotVars (i : ℕ) := matAt (18+12*i)
def offsetVars (i : ℕ) := vecAt (27+12*i)
def pointStart (q : ℕ) := 18+12*q
def testPoint (q : ℕ) := vecAt (pointStart q)
def unplace (i : ℕ) (x : Vec) := act (tr (rotVars i)) (subV x (offsetVars i))
def tileAt (s : List Z3) (i : ℕ) (z : Z3) (openCube : Bool) (y : Vec) :=
  member s openCube (unplace i (subV y (act basisVars (integerV z))))

def cellTest (x : Vec) := allF axes fun j =>
  both (.le (.const 0) (act inverseVars x j)) (ltF (act inverseVars x j) (.const 1))

def detTest (size : ℚ) := Formula.disj (.eq (det3 basisVars) (.const size)) (.eq (det3 basisVars) (.const (-size)))

def baseTest := both (eqV (offsetVars 0) zeroV) (allF axes fun i => allF axes fun j =>
  .eq (rotVars 0 i j) (.const (if i=j then 1 else 0)))

def rigidTest (n i : ℕ) := both (eqId (tr (rotVars i)) (rotVars i))
  (.le (dot (offsetVars i) (offsetVars i)) (.const ((2000*(n:ℚ))^2)))

def coverTest (s : List Z3) (q : ℕ) (sh : List Z3) := allPoint (pointStart q)
  (implies (cellTest (testPoint q)) (anyF (List.range q) fun i => anyF sh fun z => tileAt s i z false (testPoint q)))

def packTest (s : List Z3) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => allF (List.range q) fun j => allF sh fun z =>
  if i=j ∧ z=0 then .neg .bot else allPoint (pointStart q)
    (.neg (both (tileAt s i 0 true (testPoint q)) (tileAt s j z true (testPoint q))))

def latticeTest (q : ℕ) (sh : List Z3) := allF (List.range q) fun i =>
  allF axes fun k => anyF sh fun z => eqV (act (rotVars i) (tr basisVars k)) (act basisVars (integerV z))

def actionTest (s : List Z3) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => anyF (List.range q).permutations fun π => allF (List.range q) fun j =>
  let k := π[j]?.getD 0
  if k < q then anyF sh fun z => allPoint (pointStart q)
    (iffF (member s false (unplace j (unplace i (testPoint q)))) (tileAt s k z false (testPoint q)))
  else .bot

def branch (s : List Z3) (q : ℕ) : Formula :=
  let n := s.length
  let sh := shifts (200000*n)
  let tests := [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), coverTest s q sh,
    packTest s q sh, latticeTest q sh, actionTest s q sh]
  (List.range (pointStart q)).foldr Formula.ex (allF tests id)

def sentence (s : List Z3) := anyF (List.range 48) fun j => branch s (j+1)

def Term.maxVar : Term → ℕ
  | .var i => i | .const _ => 0 | .add a b | .mul a b => max a.maxVar b.maxVar

def Formula.maxVar : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.maxVar b.maxVar
  | .neg a => a.maxVar | .conj a b | .disj a b => max a.maxVar b.maxVar
  | .ex i a => max i a.maxVar

def Term.degree : Term → ℕ
  | .var _ => 1 | .const _ => 0 | .add a b => max a.degree b.degree | .mul a b => a.degree+b.degree

def Formula.degree : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.degree b.degree
  | .neg a | .ex _ a => a.degree | .conj a b | .disj a b => max a.degree b.degree

def Formula.depth : Formula → ℕ
  | .bot | .eq _ _ | .le _ _ => 0 | .neg a => a.depth
  | .conj a b | .disj a b => max a.depth b.depth | .ex _ a => a.depth+1

end Search

open Search

structure Crystal (P : Polycube) where
  q : ℕ
  small : q ≤ 48
  f : Frame q
  bounds : f.Bounds (shape P.cells) P.cells.card
  table : f.ActionTable (shape P.cells)
  covers : ∀ x, ∃ j, x ∈ f.tile (shape P.cells) j
  packs : ∀ u v, u ≠ v → Disjoint (interior (f.tile (shape P.cells) u))
    (interior (f.tile (shape P.cells) v))
  det_eq : |LinearMap.det f.basis.toLinearMap| = (q*P.cells.card : ℕ)
  basis_frobenius : (∑ j : Axis, ‖f.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2
  inverse_frobenius : (∑ j : Axis, ‖f.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2
  translations_bounded : ∀ i, ‖f.move i 0‖ ≤ 2000*(P.cells.card : ℝ)

def FrameExtraction : Prop :=
  ∀ P : Polycube, HasIsohedralTiling (shape P.cells) → Nonempty (Crystal P)

def BranchSoundness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ q : ℕ, 0 < q → (Search.branch s q).TrueAt (fun _ => 0) →
      ∃ F : Frame q, F.Bounds (shape P.cells) P.cells.card ∧
        Nonempty (F.ActionTable (shape P.cells)) ∧ F.LocalChecks (shape P.cells) P.cells.card

def BranchCompleteness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ C : Crystal P, C.f.LocalChecks (shape P.cells) P.cells.card →
      (Search.branch s C.q).TrueAt (fun _ => 0)

theorem sentence_correct_of_bridges (extract : FrameExtraction) (decode : BranchSoundness)
    (encode : BranchCompleteness) (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

abbrev Word := List Bool
inductive Op (n : ℕ) where
  | halt (answer : Bool)
  | step (next : Fin (n+1)) (symbol : Option Bool) (right : Bool)
structure Machine where
  n : ℕ
  rule : Fin (n+1) → Option Bool → Op n
structure Tape where
  left : List (Option Bool)
  here : Option Bool
  right : List (Option Bool)

def Tape.move (t : Tape) (sym : Option Bool) (right : Bool) : Tape :=
  if right then ⟨sym::t.left,t.right.head?.join,t.right.tail⟩
  else ⟨t.left.tail,t.left.head?.join,sym::t.right⟩

def Machine.run (m : Machine) : ℕ → Fin (m.n+1) → Tape → Option Bool
  | 0, _, _ => none
  | k+1, s, tape => match m.rule s tape.here with
    | .halt b => some b
    | .step t sym right => m.run k t (tape.move sym right)

def answer (m : Machine) (w : Word) (fuel : ℕ) :=
  m.run fuel 0 ⟨[],w.head?, w.tail.map some⟩

def bits (n : ℕ) : Word := if h : n=0 then [] else decide (n%2=1)::bits (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def natCode (n : ℕ) : Word := let b := bits n; List.replicate b.length true ++ [false] ++ b

def intCode (z : ℤ) : Word := [decide (z<0)] ++ natCode z.natAbs

def voxelsCode (s : List Z3) : Word := natCode s.length ++ s.flatMap fun z =>
  intCode (z 0) ++ intCode (z 1) ++ intCode (z 2)

def termCode : Term → Word
  | .var i => [false,false] ++ natCode i
  | .const r => [false,true] ++ intCode r.num ++ natCode r.den
  | .add a b => [true,false] ++ termCode a ++ termCode b
  | .mul a b => [true,true] ++ termCode a ++ termCode b

def formulaCode : Formula → Word
  | .bot => natCode 0
  | .eq a b => natCode 1 ++ termCode a ++ termCode b
  | .le a b => natCode 2 ++ termCode a ++ termCode b
  | .neg a => natCode 3 ++ formulaCode a
  | .conj a b => natCode 4 ++ formulaCode a ++ formulaCode b
  | .disj a b => natCode 5 ++ formulaCode a ++ formulaCode b
  | .ex i a => natCode 6 ++ natCode i ++ formulaCode a

def BinaryPolytime {A : Type} (encode : A → Word) (yes : A → Prop) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ b, answer m (encode a) (c*((encode a).length+1)^k) = some b ∧
    (b=true ↔ yes a)

abbrev BoundedFormula := {f : Formula // f.maxVar ≤ 600 ∧ f.degree ≤ 10 ∧ f.depth ≤ 600}

def BoundedRealDecision : Prop := BinaryPolytime (fun f : BoundedFormula => formulaCode f.val)
    (fun f => f.val.TrueAt (fun _ => 0))

def CompilerBound : Prop :=
  ∀ (bound : ∀ s : List Z3, (Search.sentence s).maxVar ≤ 600 ∧
      (Search.sentence s).degree ≤ 10 ∧ (Search.sentence s).depth ≤ 600)
    (test : BoundedFormula → Prop),
    BinaryPolytime (fun f : BoundedFormula => formulaCode f.val) test →
      BinaryPolytime voxelsCode (fun s => test ⟨Search.sentence s, bound s⟩)

def PolynomialIsohedralRecognition : Prop :=
    ∃ (m : Machine) (C k : ℕ), ∀ (P : Polycube) (s : List Z3),
      s.Nodup → s.toFinset = P.cells → ∃ b,
        answer m (voxelsCode s) (C*((voxelsCode s).length+1)^k) = some b ∧
        (b=true ↔ HasIsohedralTiling (shape P.cells))

theorem polynomialIsohedralRecognition_of_bridges
    (extract : FrameExtraction) (decode : BranchSoundness) (encode : BranchCompleteness)
    (decision : BoundedRealDecision) (compiler : CompilerBound) : PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycube
