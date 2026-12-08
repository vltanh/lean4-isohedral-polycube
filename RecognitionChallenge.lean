module

public import Mathlib

@[expose] public section

/-!
# Exact search for bounded isohedral crystals

The input is a duplicate-free list of cells representing a face-connected polycube.
The constructed real sentence holds exactly when a bounded crystal exists, and every
positive instance supplies an actual Euclidean tiling. To cover all tilings the last
two theorems assume bounded frame extraction. The polynomial-time claim additionally
assumes real decision and compilation bounds for an explicit binary Turing machine.
-/
noncomputable section

namespace IsohedralPolycube
/-- The three Cartesian coordinate indices. -/
abbrev Axis := Fin 3
/-- Euclidean three-space with its usual distance. -/
abbrev V := EuclideanSpace ℝ Axis
/-- Integer triples serving as voxel centres or lattice coordinates. -/
abbrev Z3 := Axis → ℤ
/-- All bijective Euclidean isometries of three-space, including reflections. -/
abbrev Rigid := V ≃ᵢ V
/-- The closed axis-parallel unit cube centred at the integer point c. -/
def cube (c : Z3) : Set V := {x | ∀ k, |x k - (c k : ℝ)| ≤ 1/2}
/-- The arithmetic mean of the voxel centres. The empty set has mean zero by the field convention for
division by zero. -/
def centre (s : Finset Z3) : V := WithLp.toLp 2
  (fun k => (∑ c ∈ s, (c k : ℝ)) / (s.card : ℝ))
/-- The union of the closed unit voxels translated by the negative of their common centroid. -/
def shape (s : Finset Z3) : Set V := {x | ∃ c ∈ s, x + centre s ∈ cube c}
/-- Two lattice cells share a whole square face if their centres differ by one along exactly one
coordinate. -/
def adjacent (a b : Z3) : Prop := ∃ k : Axis,
  |a k - b k| = 1 ∧ ∀ j, j ≠ k → a j = b j

/-- A nonempty finite set of voxel centres connected by paths through shared faces. -/
structure Polycube where
  cells : Finset Z3
  nonempty : cells.Nonempty
  connected : ∀ a b : {z // z ∈ cells},
    Relation.ReflTransGen (fun x y : {z // z ∈ cells} => adjacent x.1 y.1) a b

/-- There is a covering family with pairwise disjoint interiors and distinguished tile P. For every
tile, a Euclidean symmetry permutes the whole family and sends P to that tile. -/
def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)

/-- The isometry sending each point x to x + v. -/
def slide (v : V) : Rigid := IsometryEquiv.addRight v

/-- The image of a point set under translation by v. -/
def translate (v : V) (T : Set V) : Set V := slide v '' T

/-- View an integer triple as a real Euclidean vector with the same coordinates. -/
def zvec (z : Z3) : V := WithLp.toLp 2 (fun k => (z k : ℝ))

/-- An invertible real lattice basis and q rigid placements of the prototile, one of which is
distinguished and equal to the identity. -/
structure Frame (q : ℕ) where
  basis : V ≃ₗ[ℝ] V
  move : Fin q → Rigid
  base : Fin q
  base_move : move base = IsometryEquiv.refl V

namespace Frame
variable {q : ℕ} (F : Frame q)

/-- The real translation vector with lattice-basis coordinates z. -/
def shift (z : Z3) := F.basis (zvec z)

/-- The half-open fundamental parallelepiped consisting of points whose coordinates in the supplied
basis belong to [0,1). -/
def cell : Set V := {x | ∀ k, 0 ≤ (F.basis.symm x) k ∧ (F.basis.symm x) k < 1}

/-- The image of the prototile under the i-th representative isometry. -/
def rep (P : Set V) (i : Fin q) := F.move i '' P

/-- The prescribed tile obtained by applying a representative isometry and then translating by the
given lattice vector. -/
def tile (P : Set V) (j : Fin q × Z3) := translate (F.shift j.2) (F.rep P j.1)

/-- Each integer coordinate of the relative lattice offset has absolute value at most 200000n. -/
def Small (n : ℕ) (z : Z3) : Prop := ∀ k, |(z k : ℝ)| ≤ 200000 * (n : ℝ)

/-- Coordinate bounds of 2002n on the representatives and 2000n on the cell, together with a factor-30
bound on integer coordinates in terms of the largest physical shift coordinate. -/
structure Bounds (P : Set V) (n : ℕ) : Prop where
  rep_bound : ∀ i x, x ∈ F.rep P i → ∀ k, |x k| ≤ 2002 * (n : ℝ)
  cell_bound : ∀ x ∈ F.cell, ∀ k, |x k| ≤ 2000 * (n : ℝ)
  inverse_bound : ∀ z : Z3, ∀ r : ℝ, (∀ k, |F.shift z k| ≤ r) →
    ∀ k, |(z k : ℝ)| ≤ 30*r

/-- Each representative motion permutes representative indices and acts by an additive automorphism on
lattice shifts. An integer correction identifies each moved representative set with the translated
target. The base representative maps to the chosen one with zero correction. -/
structure ActionTable (P : Set V) where
  perm : Fin q → Equiv.Perm (Fin q)
  linear : Fin q → Z3 ≃+ Z3
  correction : Fin q → Fin q → Z3
  base_index : ∀ i, perm i F.base = i
  base_correction : ∀ i, correction i F.base = 0
  transport : ∀ i x z, F.move i (x + F.shift z) = F.move i x + F.shift (linear i z)
  rep_image : ∀ i j, F.move i '' F.rep P j =
    translate (F.shift (correction i j)) (F.rep P (perm i j))

/-- Every point in the fundamental cell is covered at a small offset. For each distinct representative
and relative-offset index in the bounded box, the corresponding interiors are disjoint. -/
structure LocalChecks (P : Set V) (n : ℕ) : Prop where
  cover : ∀ y ∈ F.cell, ∃ i z, Small n z ∧ y ∈ F.tile P (i,z)
  pack : ∀ i j z, Small n z → (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j,z)))

end Frame
end IsohedralPolycube

namespace IsohedralPolycube
namespace Search

/-- A polynomial expression over the rationals in real variables numbered by natural numbers, built
using sums and products. -/
inductive Term where
  | var (i : ℕ) | const (c : ℚ) | add (a b : Term) | mul (a b : Term)
  deriving Repr
/-- A first-order formula over the reals built from falsehood, polynomial equality and weak order,
Boolean connectives, and existential quantification. -/
inductive Formula where
  | bot | eq (a b : Term) | le (a b : Term) | neg (f : Formula)
  | conj (f g : Formula) | disj (f g : Formula) | ex (i : ℕ) (f : Formula)
  deriving Repr

namespace Term
/-- The real value of a polynomial expression under the assignment v to its numbered variables. -/
noncomputable def val (v : ℕ → ℝ) : Term → ℝ
  | .var i => v i | .const c => c | .add a b => val v a + val v b
  | .mul a b => val v a * val v b
end Term

/-- Truth over the real ordered field with free variables assigned by v. An existential quantifier
updates only the indicated variable. -/
def Formula.TrueAt (v : ℕ → ℝ) : Formula → Prop
  | .bot => False | .eq a b => a.val v = b.val v | .le a b => a.val v ≤ b.val v
  | .neg f => ¬ f.TrueAt v | .conj f g => f.TrueAt v ∧ g.TrueAt v
  | .disj f g => f.TrueAt v ∨ g.TrueAt v | .ex i f => ∃ r : ℝ, f.TrueAt (Function.update v i r)

/-- The conjunction of the formulas indexed by the list, with true as the empty conjunction. -/
def allF {α} (xs : List α) (p : α → Formula) := xs.foldr (fun x f => .conj (p x) f) (.neg .bot)
/-- The disjunction of the formulas indexed by the list, with false as the empty disjunction. -/
def anyF {α} (xs : List α) (p : α → Formula) := xs.foldr (fun x f => .disj (p x) f) .bot
/-- Conjunction of two search formulas. -/
def both := Formula.conj
/-- Material implication between search formulas. -/
def implies (a b : Formula) := Formula.disj (.neg a) b
/-- Logical equivalence of search formulas, expressed as implication in both directions. -/
def iffF (a b : Formula) := both (implies a b) (implies b a)
/-- The strict polynomial inequality a < b, expressed by negating b ≤ a. -/
def ltF (a b : Term) := Formula.neg (.le b a)
/-- The polynomial expression for a − b. -/
def sub (a b : Term) := Term.add a (.mul (.const (-1)) b)

/-- A triple of polynomial expressions representing a real vector. -/
abbrev Vec := Axis → Term
/-- A three-by-three matrix of polynomial expressions. -/
abbrev Mat := Axis → Axis → Term
/-- The list of all three coordinate indices in order. -/
def axes : List Axis := [0,1,2]
/-- The sum of the three coordinate expressions. -/
def sum3 (v : Vec) := Term.add (v 0) (.add (v 1) (v 2))
/-- The polynomial expression for the Euclidean dot product of two triples. -/
def dot (u v : Vec) := sum3 fun k => .mul (u k) (v k)
/-- Coordinatewise difference of two symbolic vectors. -/
def subV (u v : Vec) : Vec := fun k => sub (u k) (v k)
/-- The symbolic matrix-vector product. -/
def act (a : Mat) (x : Vec) : Vec := fun k => dot (a k) x
/-- The transpose of a symbolic matrix. -/
def tr (a : Mat) : Mat := fun i j => a j i
/-- Equality of all three coordinates of two symbolic vectors. -/
def eqV (u v : Vec) := allF axes fun k => .eq (u k) (v k)
/-- The nine equations asserting that the matrix product ab equals the identity. -/
def eqId (a b : Mat) := allF axes fun i => allF axes fun j =>
  .eq (dot (a i) (tr b j)) (.const (if i = j then 1 else 0))
/-- The three-dimensional symbolic zero vector. -/
def zeroV : Vec := fun _ => .const 0
/-- Nine consecutive real variable identifiers starting at k, arranged as a matrix in row-major order. -/
def matAt (k : ℕ) : Mat := fun i j => .var (k+3*i.val+j.val)
/-- Three consecutive real variable identifiers starting at k, arranged as a vector. -/
def vecAt (k : ℕ) : Vec := fun i => .var (k+i.val)
/-- The constant polynomial vector with the specified integer coordinates. -/
def integerV (z : Z3) : Vec := fun i => .const (z i)
/-- Universal quantification over three consecutive variables, the coordinates of a real test point. -/
def allPoint (base : ℕ) (f : Formula) := Formula.neg
  (((List.range 3).map (base+·)).foldr Formula.ex (.neg f))
/-- The sum of the squares of the nine entries of a is at most r squared. -/
def frobenius (a : Mat) (r : ℚ) := Formula.le
  (sum3 fun i => dot (a i) (a i)) (.const (r*r))

/-- All integers from −m through m in increasing order. -/
def boundedIntegers (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun j => (j : ℤ)-(m : ℤ)

/-- The Cartesian product of three copies of the integer interval [−m,m], enumerated as a list of
triples. -/
def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

/-- The rational mean of coordinate j in the input list, counting occurrences with multiplicity and
taking zero on the empty list. -/
def centroidCoordinate (s : List Z3) (j : Axis) : ℚ :=
  ((s.map (fun z => (z j : ℚ))).sum) / (s.length : ℚ)

/-- Test membership in a centred union of unit voxels. The Boolean flag selects strict coordinate
inequalities for open voxels or weak inequalities for closed voxels. -/
def member (s : List Z3) (openCube : Bool) (x : Vec) :=
  anyF s fun z => allF axes fun j =>
    let y := Term.add (x j) (.const (centroidCoordinate s j - (z j : ℚ)))
    if openCube then both (ltF (.const (-1/2)) y) (ltF y (.const (1/2)))
    else both (.le (.const (-1/2)) y) (.le y (.const (1/2)))

/-- The determinant polynomial of a three-by-three matrix. -/
def det3 (a : Mat) : Term :=
  let minor (i j : Axis) := sub (.mul (a 1 i) (a 2 j)) (.mul (a 1 j) (a 2 i))
  .add (sub (.mul (a 0 0) (minor 1 2)) (.mul (a 0 1) (minor 0 2))) (.mul (a 0 2) (minor 0 1))

/-- The nine real search variables forming the lattice basis matrix. -/
def basisVars := matAt 0
/-- The nine real search variables forming the proposed inverse basis matrix. -/
def inverseVars := matAt 9
/-- The nine variables for the linear part of the i-th rigid representative. -/
def rotVars (i : ℕ) := matAt (18+12*i)
/-- The three variables for the translation part of the i-th rigid representative. -/
def offsetVars (i : ℕ) := vecAt (27+12*i)
/-- The first variable identifier after the basis, inverse basis, and q representative placements. -/
def pointStart (q : ℕ) := 18+12*q
/-- The three real variables reserved for a universally quantified point in a branch with q
representatives. -/
def testPoint (q : ℕ) := vecAt (pointStart q)
/-- Apply the transposed linear part of representative i to x minus its offset. When that matrix is
orthogonal, this undoes the rigid placement. -/
def unplace (i : ℕ) (x : Vec) := act (tr (rotVars i)) (subV x (offsetVars i))
/-- Test membership of y in the centred voxel union moved by representative i and lattice shift z. The
flag selects open or closed voxels. -/
def tileAt (s : List Z3) (i : ℕ) (z : Z3) (openCube : Bool) (y : Vec) :=
  member s openCube (unplace i (subV y (act basisVars (integerV z))))

/-- Each coordinate of x under the proposed inverse basis belongs to [0,1). -/
def cellTest (x : Vec) := allF axes fun j =>
  both (.le (.const 0) (act inverseVars x j)) (ltF (act inverseVars x j) (.const 1))

/-- The determinant of the proposed lattice basis equals the specified size or its negative. -/
def detTest (size : ℚ) := Formula.disj (.eq (det3 basisVars) (.const size)) (.eq (det3 basisVars) (.const (-size)))

/-- Representative zero has zero translation and identity linear part. -/
def baseTest := both (eqV (offsetVars 0) zeroV) (allF axes fun i => allF axes fun j =>
  .eq (rotVars 0 i j) (.const (if i=j then 1 else 0)))

/-- Representative i has orthogonal linear part and translation of Euclidean length at most 2000n. -/
def rigidTest (n i : ℕ) := both (eqId (tr (rotVars i)) (rotVars i))
  (.le (dot (offsetVars i) (offsetVars i)) (.const ((2000*(n:ℚ))^2)))

/-- Every real point of the fundamental cell belongs to a closed voxel in one of the listed translated
representatives. -/
def coverTest (s : List Z3) (q : ℕ) (sh : List Z3) := allPoint (pointStart q)
  (implies (cellTest (testPoint q)) (anyF (List.range q) fun i => anyF sh fun z => tileAt s i z false (testPoint q)))

/-- For all listed relative offsets except an identical tile index, no real point lies in open voxels
of both the unshifted and the shifted representative. -/
def packTest (s : List Z3) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => allF (List.range q) fun j => allF sh fun z =>
  if i=j ∧ z=0 then .neg .bot else allPoint (pointStart q)
    (.neg (both (tileAt s i 0 true (testPoint q)) (tileAt s j z true (testPoint q))))

/-- Each representative linear part takes every basis column to a lattice vector with coefficient
triple in the supplied list. -/
def latticeTest (q : ℕ) (sh : List Z3) := allF (List.range q) fun i =>
  allF axes fun k => anyF sh fun z => eqV (act (rotVars i) (tr basisVars k)) (act basisVars (integerV z))

/-- Each representative motion permutes the representative tiles modulo listed translations. The
chosen integer shift for each image applies to the entire closed tile. -/
def actionTest (s : List Z3) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => anyF (List.range q).permutations fun π => allF (List.range q) fun j =>
  let k := π[j]?.getD 0
  if k < q then anyF sh fun z => allPoint (pointStart q)
    (iffF (member s false (unplace j (unplace i (testPoint q)))) (tileAt s k z false (testPoint q)))
  else .bot

/-- Existentially choose the lattice matrices and q rigid placements. Require the inverse, norm,
covolume, normalization, coverage, packing, lattice and representative-action tests with offsets
bounded by 200000 times the input length. -/
def branch (s : List Z3) (q : ℕ) : Formula :=
  let n := s.length
  let sh := shifts (200000*n)
  let tests := [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), coverTest s q sh,
    packTest s q sh, latticeTest q sh, actionTest s q sh]
  (List.range (pointStart q)).foldr Formula.ex (allF tests id)

/-- The disjunction of the geometric search branches with one through forty-eight representatives. -/
def sentence (s : List Z3) := anyF (List.range 48) fun j => branch s (j+1)

/-- The largest variable identifier appearing in a term, using zero when it contains no variables. -/
def Term.maxVar : Term → ℕ
  | .var i => i | .const _ => 0 | .add a b | .mul a b => max a.maxVar b.maxVar

/-- The largest identifier in a formula, including identifiers on quantifiers, with zero as the
default. -/
def Formula.maxVar : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.maxVar b.maxVar
  | .neg a => a.maxVar | .conj a b | .disj a b => max a.maxVar b.maxVar
  | .ex i a => max i a.maxVar

/-- A syntactic upper bound for total polynomial degree. Constants have degree zero, a variable has
degree one, product degrees add and sums take the maximum. -/
def Term.degree : Term → ℕ
  | .var _ => 1 | .const _ => 0 | .add a b => max a.degree b.degree | .mul a b => a.degree+b.degree

/-- The largest syntactic degree of any polynomial term occurring in an atomic comparison, using zero
for falsehood. -/
def Formula.degree : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.degree b.degree
  | .neg a | .ex _ a => a.degree | .conj a b | .disj a b => max a.degree b.degree

/-- The largest number of nested quantifiers along a path in the syntax tree. -/
def Formula.depth : Formula → ℕ
  | .bot | .eq _ _ | .le _ _ => 0 | .neg a => a.depth
  | .conj a b | .disj a b => max a.depth b.depth | .ex _ a => a.depth+1

def Formula.atoms : Formula → ℕ
  | .bot => 0
  | .eq _ _ | .le _ _ => 1
  | .neg f | .ex _ f => f.atoms
  | .conj f g | .disj f g => f.atoms + g.atoms

end Search

open Search

/-- A globally covering and packing lattice orbit with at most 48 representatives, a compatible
action, covolume q times the voxel count, and explicit bounds on basis, inverse and placement
sizes. -/
structure Crystal (P : Polycube) where
  q : ℕ
  small : q ≤ 48
  f : Frame q
  table : f.ActionTable (shape P.cells)
  covers : ∀ x, ∃ j, x ∈ f.tile (shape P.cells) j
  packs : ∀ u v, u ≠ v → Disjoint (interior (f.tile (shape P.cells) u))
    (interior (f.tile (shape P.cells) v))
  det_eq : |LinearMap.det f.basis.toLinearMap| = (q*P.cells.card : ℕ)
  basis_frobenius : (∑ j : Axis, ‖f.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2
  inverse_frobenius : (∑ j : Axis, ‖f.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2
  translations_bounded : ∀ i, ‖f.move i 0‖ ≤ 2000*(P.cells.card : ℝ)

/-- Every isohedrally tiling polycube has a bounded crystallographic presentation with the listed
covolume, representatives and action. This is an explicit geometric hypothesis. -/
def FrameExtraction : Prop :=
  ∀ P : Polycube, HasIsohedralTiling (shape P.cells) → Nonempty (Crystal P)

/-- A finite binary string, used for the inputs of the machine model. -/
abbrev Word := List Bool
/-- One instruction of a deterministic single-tape machine. It halts with a Boolean answer or writes a
bit or blank, moves one cell, and changes to the specified state. -/
inductive Op (n : ℕ) where
  | halt (answer : Bool)
  | step (next : Fin (n+1)) (symbol : Option Bool) (right : Bool)
/-- A deterministic (n+1)-state single-tape machine over the symbols zero, one and blank, with state
zero as its initial state. -/
structure Machine where
  n : ℕ
  rule : Fin (n+1) → Option Bool → Op n
/-- A current tape symbol and two finite lists of neighbouring cells stored nearest first. Cells
beyond either list are blank. -/
structure Tape where
  left : List (Option Bool)
  here : Option Bool
  right : List (Option Bool)

/-- Write the supplied symbol at the current cell and move one position in the indicated direction,
reading blank beyond the stored cells. -/
def Tape.move (t : Tape) (sym : Option Bool) (right : Bool) : Tape :=
  if right then ⟨sym::t.left,t.right.head?.join,t.right.tail⟩
  else ⟨t.left.tail,t.left.head?.join,sym::t.right⟩

/-- Execute the machine for at most the given instruction budget from a specified state and tape. The
result is the halting bit if reached within the budget. -/
def Machine.run (m : Machine) : ℕ → Fin (m.n+1) → Tape → Option Bool
  | 0, _, _ => none
  | k+1, s, tape => match m.rule s tape.here with
    | .halt b => some b
    | .step t sym right => m.run k t (tape.move sym right)

/-- Run the machine on the input word from state zero, with the head at the leftmost input symbol and
blanks elsewhere. -/
def answer (m : Machine) (w : Word) (fuel : ℕ) :=
  m.run fuel 0 ⟨[],w.head?, w.tail.map some⟩

/-- The binary digits of a natural number in least-significant-first order, with the empty word
encoding zero. -/
def bits (n : ℕ) : Word := if h : n=0 then [] else decide (n%2=1)::bits (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- A prefix encoding of a natural number. Its bit length in unary is followed by a zero delimiter and
the low-order-first binary digits. -/
def natCode (n : ℕ) : Word := let b := bits n; List.replicate b.length true ++ [false] ++ b

/-- A sign bit followed by the prefix encoding of the absolute value of an integer. -/
def intCode (z : ℤ) : Word := [decide (z<0)] ++ natCode z.natAbs

/-- The encoded list length followed by the three signed coordinate encodings of each voxel centre in
order. -/
def voxelsCode (s : List Z3) : Word := natCode s.length ++ s.flatMap fun z =>
  intCode (z 0) ++ intCode (z 1) ++ intCode (z 2)

/-- A prefix encoding of each term with a two-bit constructor tag, a variable index or signed rational
numerator and positive denominator where needed, followed by any subterms. -/
def termCode : Term → Word
  | .var i => [false,false] ++ natCode i
  | .const r => [false,true] ++ intCode r.num ++ natCode r.den
  | .add a b => [true,false] ++ termCode a ++ termCode b
  | .mul a b => [true,true] ++ termCode a ++ termCode b

/-- A prefix encoding of each formula using constructor tags zero through six, followed by atom terms,
a quantified variable identifier, and subformulas as appropriate. -/
def formulaCode : Formula → Word
  | .bot => natCode 0
  | .eq a b => natCode 1 ++ termCode a ++ termCode b
  | .le a b => natCode 2 ++ termCode a ++ termCode b
  | .neg a => natCode 3 ++ formulaCode a
  | .conj a b => natCode 4 ++ formulaCode a ++ formulaCode b
  | .disj a b => natCode 5 ++ formulaCode a ++ formulaCode b
  | .ex i a => natCode 6 ++ natCode i ++ formulaCode a

/-- Some fixed deterministic binary tape machine decides the predicate within c times the (encoded
input length plus one) to the k-th power, uniformly over its domain. -/
def BinaryPolytime {A : Type} (encode : A → Word) (yes : A → Prop) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ b, answer m (encode a) (c*((encode a).length+1)^k) = some b ∧
    (b=true ↔ yes a)

/-- Search formulas whose largest variable identifier, largest atomic term degree and quantifier depth
are at most 596, 3 and 597 respectively. -/
abbrev BoundedFormula := {f : Formula // f.maxVar ≤ 596 ∧ f.degree ≤ 3 ∧ f.depth ≤ 597}

/-- A polynomial-time machine decides real truth under the zero assignment for every bounded formula
in its binary encoding. This is an explicit decision-complexity hypothesis. -/
def BoundedRealDecision : Prop := BinaryPolytime (fun f : BoundedFormula => formulaCode f.val)
    (fun f => f.val.TrueAt (fun _ => 0))

/-- Every polynomial-time decision test on encoded bounded formulas remains polynomial-time after
precomposition with the specified map from voxel lists to search sentences. -/
def CompilerBound : Prop :=
  ∀ (bound : ∀ s : List Z3, (Search.sentence s).maxVar ≤ 596 ∧
      (Search.sentence s).degree ≤ 3 ∧ (Search.sentence s).depth ≤ 597)
    (test : BoundedFormula → Prop),
    BinaryPolytime (fun f : BoundedFormula => formulaCode f.val) test →
      BinaryPolytime voxelsCode (fun s => test ⟨Search.sentence s, bound s⟩)

/-- One deterministic machine recognizes isohedral tilability of every valid nonempty connected voxel
list within a fixed polynomial in its encoded bit length. -/
def PolynomialIsohedralRecognition : Prop :=
    ∃ (m : Machine) (C k : ℕ), ∀ (P : Polycube) (s : List Z3),
      s.Nodup → s.toFinset = P.cells → ∃ b,
        answer m (voxelsCode s) (C*((voxelsCode s).length+1)^k) = some b ∧
        (b=true ↔ HasIsohedralTiling (shape P.cells))

namespace Search

/-- The Euclidean point obtained by evaluating all three symbolic coordinates. -/
noncomputable def numericPoint (v : ℕ → ℝ) (x : Vec) : V :=
  WithLp.toLp 2 (fun k => (x k).val v)

/-- Evaluate the entries of a symbolic matrix at a real assignment. -/
def coefficients (v : ℕ → ℝ) (a : Mat) : Axis → Axis → ℝ :=
  fun i j => (a i j).val v

/-- Apply a real three-by-three matrix to a Euclidean vector by its three row sums. -/
def matPoint (a : Axis → Axis → ℝ) (x : V) : V := WithLp.toLp 2 fun i =>
  a i 0 * x 0 + (a i 1 * x 1 + a i 2 * x 2)

/-- Invert the affine placement using the transposed stored rotation and stored translation. -/
def inversePlacement (v : ℕ → ℝ) (i : ℕ) (x : V) : V :=
  matPoint (coefficients v (tr (rotVars i))) (x - numericPoint v (offsetVars i))

/-- The coefficient blocks represent the supplied frame precisely when their
basis, inverse basis and inverse rigid placements agree on every vector. This
condition is independent of all voxel sets, tiling predicates and search tests. -/
structure FrameCoordinates {q : ℕ} (F : Frame q) (v : ℕ → ℝ) : Prop where
  basis : ∀ x : V, matPoint (coefficients v basisVars) x = F.basis x
  inverse : ∀ x : V, matPoint (coefficients v inverseVars) x = F.basis.symm x
  placements : ∀ (i : Fin q) (x : V), inversePlacement v i.val x = (F.move i).symm x

/-- Formula clauses involving only the basis, representative isometries and
their normalisation of the lattice. No test of a spatial point occurs here. -/
def MatrixTests (s : List Z3) (q : ℕ) (v : ℕ → ℝ) : Prop :=
  (eqId inverseVars basisVars).TrueAt v ∧
  (both (frobenius basisVars (1000*(s.length : ℚ))) (frobenius inverseVars 10)).TrueAt v ∧
  (detTest ((q : ℚ)*(s.length : ℚ))).TrueAt v ∧ baseTest.TrueAt v ∧
  (allF (List.range q) (rigidTest s.length)).TrueAt v ∧
  (latticeTest q (shifts (200000*s.length))).TrueAt v

/-- The two implemented point-quantified search clauses characterize the
indexed orbit of a represented frame, globally, under its radius bounds. -/
theorem spatialTests_iff_global {q : ℕ} (F : Frame q) (v : ℕ → ℝ)
    (coords : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup)
    (bounds : F.Bounds (shape s.toFinset) s.length) :
    ((coverTest s q (shifts (200000*s.length))).TrueAt v ∧
      (packTest s q (shifts (200000*s.length))).TrueAt v) ↔
      (∀ x, ∃ t, x ∈ F.tile (shape s.toFinset) t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile (shape s.toFinset) t))
        (interior (F.tile (shape s.toFinset) u))) := by
  sorry

/-- Interpreting the implemented action clause gives one permutation for each
rigid representative and one shift for each entire image tile. Both choices
precede the universal point test. This holds for any proposed shift list. -/
theorem actionTest_iff_images {q : ℕ} (F : Frame q) (v : ℕ → ℝ)
    (coords : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup) (sh : List Z3) :
    (actionTest s q sh).TrueAt v ↔
      ∀ i : Fin q, ∃ σ : Equiv.Perm (Fin q), ∀ j : Fin q, ∃ z ∈ sh,
        F.move i '' F.rep (shape s.toFinset) j = F.tile (shape s.toFinset) (σ j,z) := by
  sorry

end Search

/-- Renumber the representatives of a lattice orbit by a permutation. -/
def Frame.reindex {q : ℕ} (F : Frame q) (e : Equiv.Perm (Fin q)) : Frame q where
  basis := F.basis
  move := fun i => F.move (e i)
  base := e.symm F.base
  base_move := by simp [F.base_move]

/-- Decode only matrices from the matrix tests. The resulting frame has the
stated numerical bounds and its rotations act by integral lattice automorphisms. -/
def MatrixDecoding : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ (q : ℕ), 0 < q → ∀ v : ℕ → ℝ, MatrixTests s q v →
    ∃ F : Frame q, FrameCoordinates F v ∧
      (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2 ∧
      (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (10 : ℝ)^2 ∧
      (∀ i, ‖F.move i 0‖ ≤ 2000*(P.cells.card : ℝ)) ∧
      ∀ i : Fin q, ∃ a : Z3 ≃+ Z3,
        ∀ x z, F.move i (x + F.shift z) = F.move i x + F.shift (a z)

/-- Encode the matrices of a crystal, after renumbering representatives, into
the finite prefix of coefficient variables. Only the matrix tests are required. -/
def MatrixEncoding : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ C : Crystal P, ∃ (e : Equiv.Perm (Fin C.q)) (w : ℕ → ℝ),
      (∀ k, pointStart C.q ≤ k → w k = 0) ∧ MatrixTests s C.q w ∧
        FrameCoordinates (C.f.reindex e) w

/-- The correction vector of every representative product lies in the search
box. Evaluating the tile equality at one point bounds its physical shift by
6004n in each coordinate, and the inverse-basis estimate gives 180120n. -/
theorem Crystal.correction_small {P : Polycube} (C : Crystal P) (i j : Fin C.q) :
    Frame.Small P.cells.card (C.table.correction i j) := by
  sorry

/-- Every satisfying assignment for the matrix-only tests decodes into a
Euclidean lattice basis and rigid placements. The column witnesses act by
automorphisms of the integer lattice, including orientation-reversing ones. -/
theorem matrixDecoding : MatrixDecoding := by
  sorry

/-- Every bounded crystal supplies all coefficients in the actual matrix
formula. Permuting the base to index zero makes its translation and linear
part equal to zero and the identity. All integer column images are inside the
enumerated shift box. -/
theorem matrixEncoding : MatrixEncoding := by
  sorry

/-- A branch satisfying the implemented search formula supplies all geometric
data for an actual isohedral tiling. No crystal extraction or algorithmic
decision theorem is required in this direction. -/
theorem sentence_sound (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) → HasIsohedralTiling (shape P.cells) := by
  sorry

/-- The constructed sentence holds exactly when the polycube admits a bounded
crystallographic presentation with the prescribed determinant and norm bounds.
This equivalence has no geometric extraction or complexity hypothesis. -/
theorem sentence_iff_bounded_crystal (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ Nonempty (Crystal P) := by
  sorry

/-- On arbitrary face-connected polycubes, extraction of a bounded crystal is
the only geometric hypothesis for equivalence with the implemented sentence. -/
theorem sentence_correct_of_extraction (extract : FrameExtraction)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

/-- A single binary Turing machine recognizes unrestricted isohedral tilings
in polynomial time if bounded frame extraction, bounded real decision, and
polynomial-time compilation into the explicit formula all hold. -/
theorem polynomialRecognition_of_extraction (extract : FrameExtraction)
    (decision : BoundedRealDecision) (compiler : CompilerBound) : PolynomialIsohedralRecognition := by
  sorry

/-- Two tapes have the same doubly infinite contents relative to their heads. -/
structure Tape.Agrees (x y : Tape) : Prop where
  leftEq : ∀ i : ℕ, x.left[i]?.join = y.left[i]?.join
  readEq : x.here = y.here
  rightEq : ∀ i : ℕ, x.right[i]?.join = y.right[i]?.join

def Tape.input (w : Word) : Tape := ⟨[], w.head?, w.tail.map some⟩

/-- A writer makes exactly `k` move/write steps before reaching a halt instruction. -/
inductive Machine.Writes (m : Machine) : Fin (m.n+1) → Tape → ℕ → Tape → Prop where
  | stop {s : Fin (m.n+1)} {t : Tape} {b : Bool} (h : m.rule s t.here = .halt b) : m.Writes s t 0 t
  | step {s : Fin (m.n+1)} {t : Tape} {s' : Fin (m.n+1)} {c : Option Bool}
      {r : Bool} {k : ℕ} {out : Tape} (h : m.rule s t.here = .step s' c r)
      (tail : m.Writes s' (t.move c r) k out) : m.Writes s t (k+1) out

/-- A polynomial-time writer in the same tape/state model used for recognition.
It finishes with its head on the first output bit, surrounded by blank tape. -/
def PolynomialWriter {A : Type} (input output : A → Word) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ t out,
    t ≤ c*((input a).length+1)^k ∧ m.Writes 0 (.input (input a)) t out ∧
      out.Agrees (.input (output a))

/-- The three-dimensional crystallographic group theorem. Its translation
subgroup has rank three and index at most 48. The statement is independent
of polycubes, choice of a reduced basis and real decision procedures. -/
def CrystallographicLattice3 : Prop :=
  ∀ G : Subgroup Rigid,
    (∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) →
    (∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) →
    ∃ A : V ≃ₗ[ℝ] V,
      (∀ v : V, slide v ∈ G ↔ ∃ z : Z3, A (zvec z) = v) ∧
      ∃ r : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (A (zvec z)) * (r i).val

/-- All tile-specific parts of bounded frame extraction follow from the
rank and index theorem for crystallographic groups. -/
theorem frameExtraction_of_lattice (latticeTheorem : CrystallographicLattice3) :
    FrameExtraction  := by
  sorry

/-- Exact recognition of unrestricted isohedral tilings, conditional on the
group-theoretic lattice input. -/
theorem sentence_correct_of_lattice (latticeTheorem : CrystallographicLattice3)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells)  := by
  sorry

/-- Single-tape polynomial-time unrestricted recognition from the crystallographic
rank and index theorem, bounded real decision and a writer for the actual sentence. -/
theorem polynomialRecognition_of_lattice_and_writer
    (latticeTheorem : CrystallographicLattice3) (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition  := by
  sorry

/-- Qualitative first Bieberbach theorem in dimension three. For a properly
discontinuous Euclidean group with relatively dense orbit, the set of linear
parts is finite. There is no cardinality or lattice conclusion in the input. -/
def BieberbachFiniteHolonomy3 : Prop :=
  ∀ G : Subgroup Rigid,
    (∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite) →
    (∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) →
    (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite

/-- The qualitative first Bieberbach theorem suffices for all basis and
index information used by the finite search. -/
theorem crystallographicLattice_of_finiteHolonomy (h : BieberbachFiniteHolonomy3) :
    CrystallographicLattice3 := by
  sorry

/-- For a valid voxel list, qualitative finiteness of the crystallographic
point group suffices for exact geometric recognition by the real sentence. -/
theorem sentence_correct_of_finiteHolonomy (h : BieberbachFiniteHolonomy3)
    (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

/-- Single-tape recognition from qualitative crystallographic finiteness,
bounded real decision, and a polynomial-time writer for the exact sentence. -/
theorem polynomialRecognition_of_finiteHolonomy
    (h : BieberbachFiniteHolonomy3) (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition := by
  sorry

/-- Every isohedral polycube tiling admits a bounded frame for the explicit
finite search, including tilings with arbitrary real placements. -/
theorem frameExtraction : FrameExtraction := by
  sorry

/-- On valid voxel lists, truth of the generated sentence is exactly
existence of an unrestricted isohedral tiling of Euclidean three-space. -/
theorem sentence_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

/-- The remaining hypotheses for polynomial time concern only the two
tape computations. All Euclidean geometry and all search bounds are derived. -/
theorem polynomialRecognition_of_writer_and_decision (decision : BoundedRealDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (Search.sentence s))) :
    PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycube

namespace IsohedralPolycube.TwoWay

inductive Action (Q : Type) where
  | stop
  | go (next : Q) (right : Bool) (emit : Option Bool)

abbrev Program (Q : Type) := Q → Option Bool → Action Q

inductive Run {Q : Type} (p : Program Q) : Q → Word → Word → Word → ℕ → Word → Prop where
  | stop {q l o} (h : p q none = .stop) : Run p q l [] o 0 o.reverse
  | right {q q' l r o b e k w} (h : p q (some b) = .go q' true e)
      (tail : Run p q' (b::l) r (o ++ e.toList) k w) :
      Run p q l (b::r) o (k+1) w
  | left {q q' l r o b e k w} (h : p q r.head? = .go q' false e)
      (tail : Run p q' l (b::r) (o ++ e.toList) k w) :
      Run p q (b::l) r o (k+1) w

theorem singleTape_of_run {Q : Type} [Fintype Q] (p : Program Q) (initial : Q) :
    ∃ m : Machine, ∀ (input output : Word) (k : ℕ),
      Run p initial [] input [] k output →
      ∃ j ≤ (2*(input.length+k)+6)*(k+1), ∃ v,
        m.Writes 0 (.input input) j v ∧ v.Agrees (.input output) := by
  sorry

end IsohedralPolycube.TwoWay

namespace IsohedralPolycube.FieldTape

open Search

inductive Event where
  | bit (value : Bool)
  | number (digits : Word)
  deriving DecidableEq

def Event.render : Event → Word
  | .bit b => [b]
  | .number ds => List.replicate ds.length true ++ false :: ds

def pairs (xs : Word) : Word := xs.flatMap fun b => [false,b]

def Event.source : Event → Word
  | .bit b => [false,b]
  | .number ds => [true,false] ++ pairs ds.reverse ++ [true,true]

def source (events : List Event) : Word := events.reverse.flatMap Event.source

def rendered (events : List Event) : Word := events.flatMap Event.render

def termEvents : Term → List Event
  | .var i => [.bit false,.bit false,.number (bits i)]
  | .const r => [.bit false,.bit true,.bit (decide (r.num<0)),
      .number (bits r.num.natAbs),.number (bits r.den)]
  | .add a b => [.bit true,.bit false] ++ termEvents a ++ termEvents b
  | .mul a b => [.bit true,.bit true] ++ termEvents a ++ termEvents b

def formulaEvents : Formula → List Event
  | .bot => [.number (bits 0)]
  | .eq a b => [.number (bits 1)] ++ termEvents a ++ termEvents b
  | .le a b => [.number (bits 2)] ++ termEvents a ++ termEvents b
  | .neg f => [.number (bits 3)] ++ formulaEvents f
  | .conj a b => [.number (bits 4)] ++ formulaEvents a ++ formulaEvents b
  | .disj a b => [.number (bits 5)] ++ formulaEvents a ++ formulaEvents b
  | .ex i f => [.number (bits 6),.number (bits i)] ++ formulaEvents f

def treeTape (f : Formula) : Word := source (formulaEvents f)

theorem event_writer_quadratic :
    ∃ m : Machine, ∀ es : List Event, ∃ k t, k ≤ 24*((source es).length+1)^2 ∧
      m.Writes 0 (.input (source es)) k t ∧ t.Agrees (.input (rendered es)) := by
  sorry

theorem treeTape_length (f : Formula) : (treeTape f).length ≤ 4*(formulaCode f).length := by
  sorry

theorem formula_writer : PolynomialWriter treeTape formulaCode := by
  sorry

end IsohedralPolycube.FieldTape

namespace IsohedralPolycube.VoxelTape

def digits : Word → Word
  | [] => [true]
  | b::ds => false :: b :: digits ds

def signed (z : ℤ) : Word := decide (z<0) :: digits (bits z.natAbs)

def coordinates (s : List Z3) : List ℤ := s.flatMap fun z => [z 0,z 1,z 2]

def records (s : List Z3) : Word :=
  digits (bits s.length) ++ (coordinates s).flatMap signed

theorem records_length (s : List Z3) : (records s).length = (voxelsCode s).length := by
  sorry

theorem records_writer_quadratic :
    ∃ m : Machine, ∀ s : List Z3, ∃ k t, k ≤ 5*((voxelsCode s).length+1)^2 ∧
      m.Writes 0 (.input (voxelsCode s)) k t ∧ t.Agrees (.input (records s)) := by
  sorry

theorem compilerBound_of_record_tree_writer (middle : PolynomialWriter records
    (fun s => FieldTape.treeTape (Search.sentence s))) : CompilerBound := by
  sorry

end IsohedralPolycube.VoxelTape

namespace IsohedralPolycube

theorem polynomialRecognition_of_record_tree_writer_and_decision (decision : BoundedRealDecision)
    (middle : PolynomialWriter VoxelTape.records (fun s => FieldTape.treeTape (Search.sentence s))) :
    PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycube

namespace IsohedralPolycube.Search.Projection

inductive Aff where
  | param (t : Term)
  | coord (j : ℕ)
  | add (a b : Aff)
  | scale (c : Term) (a : Aff)

def Aff.slope (i : ℕ) : Aff → Term
  | .param _ => .const 0
  | .coord j => .const (if j = i then 1 else 0)
  | .add a b => .add (a.slope i) (b.slope i)
  | .scale c a => .mul c (a.slope i)

def Aff.drop (i : ℕ) : Aff → Aff
  | .param t => .param t
  | .coord j => if j = i then .param (.const 0) else .coord j
  | .add a b => .add (a.drop i) (b.drop i)
  | .scale c a => .scale c (a.drop i)

structure Fraction where
  num : Aff
  den : Term

def root (i : ℕ) (a : Aff) : Fraction :=
  let c := a.slope i
  ⟨.scale (.mul (.const (-1)) c) (a.drop i), .mul c c⟩

inductive Matrix where
  | bot
  | le (a : Aff)
  | neg (a : Matrix)
  | conj (a b : Matrix)
  | disj (a b : Matrix)

def Matrix.roots (i : ℕ) : Matrix → List Fraction
  | .bot => []
  | .le a => [root i a]
  | .neg a => a.roots i
  | .conj a b | .disj a b => a.roots i ++ b.roots i

def Matrix.substitute (i : ℕ) (s : Fraction) : Matrix → Matrix
  | .bot => .bot
  | .le a => .le (.add (.scale s.den (a.drop i)) (.scale (a.slope i) s.num))
  | .neg a => .neg (a.substitute i s)
  | .conj a b => .conj (a.substitute i s) (b.substitute i s)
  | .disj a b => .disj (a.substitute i s) (b.substitute i s)

def origin : Fraction := ⟨.param (.const 0), .const 1⟩

def shift (a : Fraction) (k : ℚ) : Fraction :=
  ⟨.add a.num (.param (.mul (.const k) a.den)), a.den⟩

def mid (a b : Fraction) : Fraction :=
  ⟨.add (.scale b.den a.num) (.scale a.den b.num), .mul (.const 2) (.mul a.den b.den)⟩

def samples (rs : List Fraction) : List Fraction :=
  ((([origin] ++ rs) ++ rs.map (fun a => shift a (-1))) ++ rs.map (fun a => shift a 1)) ++
    rs.flatMap (fun a => rs.map (mid a))

def Matrix.guarded (f : Matrix) (i : ℕ) (s : Fraction) : Matrix :=
  .conj (.neg (.le (.param s.den))) (f.substitute i s)

def Matrix.elim (i : ℕ) (f : Matrix) : Matrix :=
  (samples (f.roots i)).foldr (fun s g => .disj (f.guarded i s) g) .bot

def readTerm (d : ℕ) : Term → Aff
  | .const c => .param (.const c)
  | .var j => if j < d then .param (.var j) else .coord (j-d)
  | .add a b => .add (readTerm d a) (readTerm d b)
  | .mul a b => .scale a (readTerm d b)

def weak (a b : Aff) : Matrix := .le (.add a (.scale (.const (-1)) b))

def readFormula (d : ℕ) : Formula → Matrix
  | .bot => .bot
  | .le a b => weak (readTerm d a) (readTerm d b)
  | .eq a b => .conj (weak (readTerm d a) (readTerm d b)) (weak (readTerm d b) (readTerm d a))
  | .neg f => .neg (readFormula d f)
  | .conj f g => .conj (readFormula d f) (readFormula d g)
  | .disj f g => .disj (readFormula d f) (readFormula d g)
  | .ex j f => (readFormula d f).elim (j-d)

def Aff.emit : Aff → Term
  | .param t => t
  | .coord _ => .const 0
  | .scale c a => .mul c a.emit
  | .add a b => .add a.emit b.emit

def Matrix.emit : Matrix → Formula
  | .bot => .bot
  | .le a => .le a.emit (.const 0)
  | .neg f => .neg f.emit
  | .conj f g => .conj f.emit g.emit
  | .disj f g => .disj f.emit g.emit

def tests (s : List Z3) (q : ℕ) : List Formula :=
  let n := s.length
  let sh := shifts (200000*n)
  [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), coverTest s q sh,
    packTest s q sh, latticeTest q sh, actionTest s q sh]

def frameMatrix (s : List Z3) (q : ℕ) : Formula :=
  (readFormula (pointStart q) (allF (tests s q) id)).emit

def frameBranch (s : List Z3) (q : ℕ) : Formula :=
  (List.range (pointStart q)).foldr Formula.ex (frameMatrix s q)

def existentialSentence (s : List Z3) := anyF (List.range 48) fun j => frameBranch s (j+1)

theorem frameMatrix_quantifier_free (s : List Z3) (q : ℕ) : (frameMatrix s q).depth = 0 := by
  sorry

theorem frame_variable_bound (j : ℕ) (hj : j ∈ List.range 48) : pointStart (j+1) ≤ 594 := by
  sorry

theorem existentialSentence_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (existentialSentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

theorem frameMatrix_atom_bound (s : List Z3) (j : ℕ) (hj : j ∈ List.range 48) :
    (frameMatrix s (j+1)).atoms ≤ (2*(formulaCode (sentence s)).length)^512 := by
  sorry

def zeroPadding (q : ℕ) : Formula :=
  allF ((List.range 594).filter fun i => decide (pointStart q ≤ i)) fun i =>
    .eq (.var i) (.const 0)

def pooledMatrix (s : List Z3) : Formula := anyF (List.range 48) fun j =>
  .conj (zeroPadding (j+1)) (frameMatrix s (j+1))

def feasible (f : Formula) : Prop :=
  ∃ v : ℕ → ℝ, (∀ k, 594 ≤ k → v k = 0) ∧ f.TrueAt v

abbrev QuantifierFreeFormula := {f : Formula // f.depth = 0}

def FrameFeasibilityDecision : Prop :=
  BinaryPolytime (fun f : QuantifierFreeFormula => formulaCode f.val) (fun f => feasible f.val)

theorem pooledMatrix_quantifier_free (s : List Z3) : (pooledMatrix s).depth = 0 := by
  sorry

theorem pooledMatrix_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) : feasible (pooledMatrix s) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

theorem pooledMatrix_encoding_polynomial :
    ∃ C : ℕ, ∀ s : List Z3, (formulaCode (pooledMatrix s)).length ≤
      C*((voxelsCode s).length+1)^78336 := by
  sorry

theorem recognition_of_frame_feasibility (decision : FrameFeasibilityDecision)
    (writer : PolynomialWriter voxelsCode (fun s => formulaCode (pooledMatrix s))) :
    PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycube.Search.Projection

namespace IsohedralPolycube.PhysicalCorrectness
theorem recognition_of_bounded_real_decision (decision : BoundedRealDecision) :
    PolynomialIsohedralRecognition := by
  sorry
end IsohedralPolycube.PhysicalCorrectness

namespace IsohedralPolycube
theorem bounded_real_decision : BoundedRealDecision := by
  sorry
theorem polynomial_isohedral_recognition : PolynomialIsohedralRecognition := by
  sorry
end IsohedralPolycube
