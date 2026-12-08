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

end Search

open Search

/-- A globally covering and packing lattice orbit with at most 48 representatives, a compatible
action, covolume q times the voxel count, and explicit bounds on basis, inverse and placement
sizes. -/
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

/-- Every isohedrally tiling polycube has a bounded crystallographic presentation with the listed
covolume, representatives and action. This is an explicit geometric hypothesis. -/
def FrameExtraction : Prop :=
  ∀ P : Polycube, HasIsohedralTiling (shape P.cells) → Nonempty (Crystal P)

/-- Every true positive-q search branch for a valid voxel list yields a frame with the specified
coordinate bounds, action table and bounded coverage and packing checks. -/
def BranchSoundness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ q : ℕ, 0 < q → (Search.branch s q).TrueAt (fun _ => 0) →
      ∃ F : Frame q, F.Bounds (shape P.cells) P.cells.card ∧
        Nonempty (F.ActionTable (shape P.cells)) ∧ F.LocalChecks (shape P.cells) P.cells.card

/-- Given a bounded crystallographic presentation and its local checks, the corresponding branch of
the real search sentence is true on the valid voxel list. -/
def BranchCompleteness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ C : Crystal P, C.f.LocalChecks (shape P.cells) P.cells.card →
      (Search.branch s C.q).TrueAt (fun _ => 0)

/-- Assuming frame extraction and both directions of branch interpretation, the real sentence for a
valid voxel list is true exactly when the polycube tiles isohedrally. -/
theorem sentence_correct_of_bridges (extract : FrameExtraction) (decode : BranchSoundness)
    (encode : BranchCompleteness) (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  sorry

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
are at most 600, 10 and 600 respectively. -/
abbrev BoundedFormula := {f : Formula // f.maxVar ≤ 600 ∧ f.degree ≤ 10 ∧ f.depth ≤ 600}

/-- A polynomial-time machine decides real truth under the zero assignment for every bounded formula
in its binary encoding. This is an explicit decision-complexity hypothesis. -/
def BoundedRealDecision : Prop := BinaryPolytime (fun f : BoundedFormula => formulaCode f.val)
    (fun f => f.val.TrueAt (fun _ => 0))

/-- Every polynomial-time decision test on encoded bounded formulas remains polynomial-time after
precomposition with the specified map from voxel lists to search sentences. -/
def CompilerBound : Prop :=
  ∀ (bound : ∀ s : List Z3, (Search.sentence s).maxVar ≤ 600 ∧
      (Search.sentence s).degree ≤ 10 ∧ (Search.sentence s).depth ≤ 600)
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

/-- Assuming the three geometric bridges, bounded real decision and polynomial-time compilation, one
polynomial-time machine recognizes every valid voxel list. -/
theorem polynomialIsohedralRecognition_of_bridges
    (extract : FrameExtraction) (decode : BranchSoundness) (encode : BranchCompleteness)
    (decision : BoundedRealDecision) (compiler : CompilerBound) : PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycube
