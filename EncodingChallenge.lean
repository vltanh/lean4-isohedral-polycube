module

public import Mathlib

@[expose] public section

/-!
# A fixed-variable polynomial search sentence

A finite list of integer triples generates a first-order formula over the ordered
real field. A branch has at most 48 representatives and binds three coordinates
for each point test. We record bounds on the variable identifiers, total degrees
of atomic polynomials and nesting depth, along with the number of candidate
integer shifts. The thresholds hold for every voxel list, including empty lists
and lists with duplicates. This statement concerns the syntax that is built.
-/
namespace IsohedralPolycube

/-- The three Cartesian coordinate indices. -/
abbrev Axis := Fin 3
/-- Integer triples serving as voxel centres or lattice coordinates. -/
abbrev Z3 := Axis → ℤ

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

/-- Every generated sentence has maximum variable identifier exactly 596, atomic
polynomial degree exactly three and quantifier nesting depth exactly 597.
The determinant attains the cubic bound; the last branch attains the other two. -/
theorem syntax_exact (s : List Z3) : (sentence s).maxVar = 596 ∧
    (sentence s).degree = 3 ∧ (sentence s).depth = 597 := by
  sorry

/-- The list of triples with each coordinate between −m and m has exactly (2m + 1) cubed entries. -/
theorem shifts_length (m : ℕ) : (shifts m).length = (2*m+1)^3 := by
  sorry

/-- Number of atomic equalities and inequalities in the expanded formula tree.
Repeated occurrences are counted separately and Boolean constants contribute zero. -/
def Formula.atoms : Formula → ℕ
  | .bot => 0
  | .eq _ _ | .le _ _ => 1
  | .neg f | .ex _ f => f.atoms
  | .conj f g | .disj f g => f.atoms + g.atoms

/-- Uniform upper bound on the number of atomic constraints in each branch.
The parameters count input voxels, shifts, and orbit representatives. -/
def atomBudget (n shifts q : ℕ) : ℕ :=
  31 + 10*q + q*(shifts*(n*6)) + q*(q*(shifts*(12*n))) +
    q*(3*(shifts*3)) + q*(q.factorial*(q*(shifts*(24*n))))

/-- The actual disjunction has quartic growth in the voxel count. Its one-
representative cover test gives the lower bound. All at most 48 branches,
including their permutation and whole-tile tests, contribute to the upper bound. -/
theorem sentence_atom_bounds (s : List Z3) :
    6*s.length*(400000*s.length+1)^3 ≤ (sentence s).atoms ∧
    (sentence s).atoms ≤ 48*atomBudget s.length ((400000*s.length+1)^3) 48 := by
  sorry

end Search

/-- A finite binary string, used for the inputs of the machine model. -/
abbrev Word := List Bool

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

/-- The total number of magnitude digits across all three signed voxel coordinates. -/
def coordinateDigits (s : List Z3) : ℕ :=
  (s.map fun z => (bits (z 0).natAbs).length + (bits (z 1).natAbs).length +
    (bits (z 2).natAbs).length).sum

/-- Exact length of the self-delimiting input code: two bits per coordinate
before its doubled magnitude length, plus the code for the number of cells. -/
theorem voxelsCode_length (s : List Z3) : (voxelsCode s).length =
    1 + 2*(bits s.length).length + 6*s.length + 2*coordinateDigits s := by
  sorry

/-- The number of atomic constraints in the real formula is bounded by an
explicit polynomial of degree four in the actual binary input length. -/
theorem sentence_atoms_le_input_bits (s : List Z3) :
    (Search.sentence s).atoms ≤ 48*Search.atomBudget (voxelsCode s).length
      ((400000*(voxelsCode s).length+1)^3) 48 := by
  sorry

open Search

/-- Prefix codes for terms and formulas. Rational constants include a signed
binary numerator and an unsigned, positive, binary denominator. -/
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

/-- Every connective, binder, identifier, signed numerator and denominator in
the *actual prefix code* is charged. The absolute constants are independent
of the voxel list and the bound holds without the polycube promise. -/
theorem sentence_encoding_polynomial :
    ∃ C : ℕ, ∀ s : List Z3, (formulaCode (sentence s)).length ≤
      C*((voxelsCode s).length+1)^153  := by
  sorry

/-- Different input lists have different bit encodings. -/
theorem voxelsCode_injective : Function.Injective voxelsCode := by
  sorry

end IsohedralPolycube
