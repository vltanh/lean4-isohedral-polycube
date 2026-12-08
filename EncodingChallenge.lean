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

namespace IsohedralPolycube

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

end IsohedralPolycube

namespace IsohedralPolycube

structure Tape.Agrees (x y : Tape) : Prop where
  leftEq : ∀ i : ℕ, x.left[i]?.join = y.left[i]?.join
  readEq : x.here = y.here
  rightEq : ∀ i : ℕ, x.right[i]?.join = y.right[i]?.join

def Tape.input (w : Word) : Tape := ⟨[], w.head?, w.tail.map some⟩

inductive Machine.Writes (m : Machine) : Fin (m.n+1) → Tape → ℕ → Tape → Prop where
  | stop {s : Fin (m.n+1)} {t : Tape} {b : Bool} (h : m.rule s t.here = .halt b) : m.Writes s t 0 t
  | step {s : Fin (m.n+1)} {t : Tape} {s' : Fin (m.n+1)} {c : Option Bool}
      {r : Bool} {k : ℕ} {out : Tape} (h : m.rule s t.here = .step s' c r)
      (tail : m.Writes s' (t.move c r) k out) : m.Writes s t (k+1) out

end IsohedralPolycube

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

end IsohedralPolycube.FieldTape

namespace IsohedralPolycube.VoxelTape

def digits : Word → Word
  | [] => [true]
  | b::ds => false :: b :: digits ds

def signed (z : ℤ) : Word := decide (z<0) :: digits (bits z.natAbs)

def coordinates (s : List Z3) : List ℤ := s.flatMap fun z => [z 0,z 1,z 2]

def records (s : List Z3) : Word :=
  digits (bits s.length) ++ (coordinates s).flatMap signed

end IsohedralPolycube.VoxelTape

namespace IsohedralPolycube.CarryTape

abbrev Column := Bool × Bool

def columns (xs : List Column) : Word := xs.flatMap fun p => [p.1,p.2]

def input (xs : List Column) : Word := columns (xs ++ [(false,false)])

def parity (a b c : Bool) := xor (xor a b) c

def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

def lowDigits : Bool → List Column → Word
  | _, [] => []
  | c, (a,b)::xs => parity a b c :: lowDigits (carry a b c) xs

def result (xs : List Column) : Word := (lowDigits false (xs ++ [(false,false)])).reverse

def digit (b : Bool) : ℕ := if b then 1 else 0

def value : Word → ℕ
  | [] => 0
  | b :: bs => digit b + 2*value bs

def align : Word → Word → List Column
  | [],ys => ys.map fun b => (false,b)
  | a::as,[] => (a::as).map fun b => (b,false)
  | a::as,b::bs => (a,b)::align as bs

def operands (p : ℕ × ℕ) : List Column := align (bits p.1) (bits p.2)

theorem adder_quadratic :
    ∃ m : Machine, ∀ xs : List Column, ∃ k t, k ≤ 6*((input xs).length+1)^2 ∧
      m.Writes 0 (.input (input xs)) k t ∧ t.Agrees (.input (result xs)) := by
  sorry

theorem sum_of_operands (p : ℕ × ℕ) :
    value (result (operands p)).reverse = p.1 + p.2 := by
  sorry

end IsohedralPolycube.CarryTape

namespace IsohedralPolycube.ShortDivision

open CarryTape

def divide (d : ℕ) : Word → Word × ℕ
  | [] => ([],0)
  | b::bs =>
    let (qs,r) := divide d bs
    let t := 2*r + digit b
    if d ≤ t then (true::qs,t-d) else (false::qs,t)

theorem divide_spec (d : ℕ) (hd : 0 < d) (bs : Word) :
    let (qs,r) := divide d bs
    qs.length = bs.length ∧ r < d ∧ value bs = d*value qs+r := by
  sorry

def fields (z : ℤ) (d : ℕ) : ℤ × ℕ :=
  if d=0 then (0,1) else
    let w := bits z.natAbs
    let g := d.gcd (divide d w).2
    (z.sign * (value (divide g w).1 : ℤ),d/g)

theorem fields_correct (z : ℤ) (d : ℕ) :
    fields z d = ((mkRat z d).num,(mkRat z d).den) := by
  sorry

def rational (z : ℤ) (d : ℕ) : ℚ :=
  ⟨(fields z d).1,(fields z d).2,
    by rw [fields_correct]; exact (mkRat z d).den_nz,
    by rw [fields_correct]; exact (mkRat z d).reduced⟩

theorem rational_correct (z : ℤ) (d : ℕ) : rational z d = mkRat z d := by
  sorry

end IsohedralPolycube.ShortDivision

namespace IsohedralPolycube.CoefficientTable

open Search

def addRows : List Z3 → Z3 → Z3
  | [], acc => acc
  | z :: zs, acc => addRows zs ![acc 0 + z 0, acc 1 + z 1, acc 2 + z 2]

def centers (s : List Z3) : Axis → ℚ :=
  let t := addRows s 0
  ![ShortDivision.rational (t 0) s.length, ShortDivision.rational (t 1) s.length,
    ShortDivision.rational (t 2) s.length]

def shift (c : ℚ) (z : ℤ) : ℤ × ℕ := (c.num - z * (c.den : ℤ), c.den)

abbrev Row := Axis → ℤ × ℕ

abbrev Table := List Row

def table (s : List Z3) : Table :=
  let c := centers s
  s.map fun z => ![shift (c 0) (z 0),shift (c 1) (z 1),shift (c 2) (z 2)]

def rowWord (t : Row) : Word := axes.flatMap fun j =>
  VoxelTape.signed (t j).1 ++ VoxelTape.digits (bits (t j).2)

def tableWord (t : Table) : Word := VoxelTape.digits (bits t.length) ++ t.flatMap rowWord

def member (t : Table) (openCube : Bool) (x : Vec) :=
  anyF t fun r => allF axes fun j =>
    let y := Term.add (x j) (.const (mkRat (r j).1 (r j).2))
    if openCube then both (ltF (.const (-1/2)) y) (ltF y (.const (1/2)))
    else both (.le (.const (-1/2)) y) (.le y (.const (1/2)))

def tile (t : Table) (i : ℕ) (z : Z3) (openCube : Bool) (y : Vec) :=
  member t openCube (unplace i (subV y (act basisVars (integerV z))))

def cover (t : Table) (q : ℕ) (sh : List Z3) := allPoint (pointStart q)
  (implies (cellTest (testPoint q)) (anyF (List.range q) fun i =>
    anyF sh fun z => tile t i z false (testPoint q)))

def pack (t : Table) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => allF (List.range q) fun j => allF sh fun z =>
    if i=j ∧ z=0 then .neg .bot else allPoint (pointStart q)
      (.neg (both (tile t i 0 true (testPoint q)) (tile t j z true (testPoint q))))

def action (t : Table) (q : ℕ) (sh : List Z3) :=
  allF (List.range q) fun i => anyF (List.range q).permutations fun π =>
    allF (List.range q) fun j =>
      let k := π[j]?.getD 0
      if k < q then anyF sh fun z => allPoint (pointStart q)
        (iffF (member t false (unplace j (unplace i (testPoint q))))
          (tile t k z false (testPoint q)))
      else .bot

def branch (t : Table) (q : ℕ) : Formula :=
  let n := t.length
  let sh := shifts (200000*n)
  let tests := [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), cover t q sh,
    pack t q sh, latticeTest q sh, action t q sh]
  (List.range (pointStart q)).foldr Formula.ex (allF tests id)

def instantiate (t : Table) := anyF (List.range 48) fun j => branch t (j+1)

theorem shift_correct (c : ℚ) (z : ℤ) :
    shift c z = ((c-(z:ℚ)).num,(c-(z:ℚ)).den) := by
  sorry

theorem tableWord_length (s : List Z3) :
    (tableWord (table s)).length ≤ 1 + 2*(bits s.length).length +
      3*s.length*(6*(voxelsCode s).length+7) := by
  sorry

theorem instantiate_correct (s : List Z3) : instantiate (table s) = Search.sentence s := by
  sorry

end IsohedralPolycube.CoefficientTable

namespace IsohedralPolycube.RecordCompiler

open VoxelTape CoefficientTable

abbrev Reader (A : Type) := Word → Option (A × Word)

def readNat : Reader ℕ
  | true::rest => some (0,rest)
  | false::b::xs => do
    let (n,rest) ← readNat xs
    return (CarryTape.digit b + 2*n,rest)
  | _ => none

def readInt : Reader ℤ
  | [] => none
  | b::xs => do
    let (n,rest) ← readNat xs
    return (if b then -(n:ℤ) else (n:ℤ),rest)

def triple {A : Type} (code : A → Word) (r : Axis → A) : Word :=
  code (r 0) ++ code (r 1) ++ code (r 2)

def readTriple {A : Type} (read : Reader A) : Reader (Axis → A) := fun w => do
  let (x,u) ← read w
  let (y,v) ← read u
  let (z,rest) ← read v
  return (![x,y,z],rest)

def readMany {A : Type} (read : Reader A) : ℕ → Reader (List A)
  | 0,w => some ([],w)
  | n+1,w => do
    let (x,u) ← read w
    let (xs,rest) ← readMany read n u
    return (x::xs,rest)

def counted {A : Type} (read : Reader A) : Reader (List A) := fun w => do
  let (n,u) ← readNat w
  readMany read n u

def readRecords := counted (readTriple readInt)

def field (p : ℤ × ℕ) : Word := signed p.1 ++ digits (bits p.2)

def readField : Reader (ℤ × ℕ) := fun w => do
  let (a,u) ← readInt w
  let (b,rest) ← readNat u
  return ((a,b),rest)

def readTable := counted (readTriple readField)

def prepare (w : Word) : Option Word := do
  let (s,rest) ← readRecords w
  if rest.isEmpty then return tableWord (table s) else none

def expand (w : Word) : Option Word := do
  let (t,rest) ← readTable w
  if rest.isEmpty then return FieldTape.treeTape (instantiate t) else none

theorem readRecords_prefix (s : List Z3) (suffix : Word) :
    readRecords (records s ++ suffix) = some (s,suffix) := by
  sorry

theorem readTable_prefix (t : Table) (suffix : Word) :
    readTable (tableWord t ++ suffix) = some (t,suffix) := by
  sorry

theorem prepare_correct (s : List Z3) : prepare (records s) = some (tableWord (table s)) := by
  sorry

theorem expand_correct (t : Table) : expand (tableWord t) = some (FieldTape.treeTape (instantiate t)) := by
  sorry

theorem generate_correct (s : List Z3) :
    (prepare (records s)).bind expand = some (FieldTape.treeTape (Search.sentence s)) := by
  sorry

theorem generate_output_bound : ∃ C : ℕ, ∀ s : List Z3,
    (FieldTape.treeTape (instantiate (table s))).length ≤ C*((records s).length+1)^153 := by
  sorry

end IsohedralPolycube.RecordCompiler

namespace IsohedralPolycube

def PolynomialWriter {A : Type} (input output : A → Word) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ t out,
    t ≤ c*((input a).length+1)^k ∧ m.Writes 0 (.input (input a)) t out ∧
      out.Agrees (.input (output a))

end IsohedralPolycube

namespace IsohedralPolycube.BoundedLoop

def packet {X : Type} (encode : X → Word) : Sum X Word → Word
  | .inl x => false :: encode x
  | .inr w => true :: w

inductive Path {X : Type} (encode : X → Word) (next : X → Sum X Word) (room : ℕ) :
    X → ℕ → Word → Prop where
  | done {x w} (space : (encode x).length ≤ room) (step : next x = .inr w) : Path encode next room x 1 w
  | more {x y n w} (space : (encode x).length ≤ room) (step : next x = .inl y)
      (tail : Path encode next room y n w) : Path encode next room x (n+1) w

theorem polynomialWriter_of_path {A X : Type} (encode : X → Word) (next : X → Sum X Word)
    (start : A → X) (out : A → Word) (T a R b : ℕ)
    (writer : PolynomialWriter encode (fun x => packet encode (next x)))
    (trace : ∀ v, ∃ n ≤ T*((encode (start v)).length+1)^a,
      Path encode next (R*((encode (start v)).length+1)^b) (start v) n (out v)) :
    PolynomialWriter (fun v => encode (start v)) out := by
  sorry

end IsohedralPolycube.BoundedLoop

namespace IsohedralPolycube

theorem PolynomialWriter.comp {A : Type} {p q r : A → Word}
    (first : PolynomialWriter p q) (second : PolynomialWriter q r) : PolynomialWriter p r := by
  sorry

end IsohedralPolycube

namespace IsohedralPolycube.SweepMachine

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

theorem sweep_writer {Q} [Fintype Q] (p : Program Q) (q : Q) :
    PolynomialWriter (id : Word → Word) (sweep p q) := by
  sorry

theorem bounded_program {A X Q : Type} [Fintype Q] (p : Program Q) (q : Q)
    (encode : X → Word) (next : X → Sum X Word)
    (initial : A → X) (out : A → Word) (T a R b : ℕ)
    (instruction : ∀ x, sweep p q (encode x) = BoundedLoop.packet encode (next x))
    (trace : ∀ v, ∃ n ≤ T*((encode (initial v)).length+1)^a,
      BoundedLoop.Path encode next (R*((encode (initial v)).length+1)^b) (initial v) n (out v)) :
    PolynomialWriter (fun v => encode (initial v)) out := by
  sorry

end IsohedralPolycube.SweepMachine

namespace IsohedralPolycube.ColumnSum

open CarryTape

structure Bank where
  extra : ℕ
  planes : List Word
  widthEq : ∀ w ∈ planes, w.length = extra+1

def encode (b : Bank) :=
  List.replicate (b.extra+1) true ++ false :: b.planes.flatMap VoxelTape.digits

def weight : List Word → ℕ
  | [] => 0
  | w::ws => (w.map digit).sum + 2*weight ws

def planes : ℕ → List Word → List Word
  | 0,_ => []
  | n+1,ws => (ws.map fun w => w.head?.getD false) :: planes n (ws.map List.tail)

theorem planes_size (n : ℕ) (ws : List Word) :
    (planes n ws).length = n ∧ ∀ p ∈ planes n ws, p.length = ws.length := by
  sorry

def operands (n : ℕ) (z : ℕ) (zs : List ℕ) : Bank :=
  let ws := (z::zs).map bits
  ⟨zs.length,planes n ws,fun p hp => by simpa [ws] using (planes_size n ws).2 p hp⟩

theorem multiAdd_correct_writer :
    ∃ (m : Machine) (C d : ℕ), ∀ b : Bank, ∃ k v w, k ≤ C*((encode b).length+1)^d ∧
      m.Writes 0 (.input (encode b)) k v ∧ v.Agrees (.input w) ∧
      w.length=b.planes.length ∧ value w=weight b.planes % 2^b.planes.length := by
  sorry

end IsohedralPolycube.ColumnSum

namespace IsohedralPolycube.CentroidBanks

open ColumnSum CarryTape

def part (negative : Bool) (z : ℤ) : ℕ := (if negative then -z else z).toNat

def inputs (s : List Z3) (j : Axis) (neg : Bool) := s.map fun a => part neg (a j)

def width (s : List Z3) := 2*(voxelsCode s).length+1

def bank (s : List Z3) (j : Axis) (negative : Bool) : Bank :=
  ColumnSum.operands (width s) 0 (inputs s j negative)

theorem bank_size (s : List Z3) (j : Axis) (neg : Bool) :
    (encode (bank s j neg)).length ≤ 10*((voxelsCode s).length+1)^2 := by
  sorry

theorem centroid_adder :
    ∃ (m : Machine) (C d : ℕ), ∀ (s : List Z3) (j : Axis) (neg : Bool),
      ∃ k v w, k ≤ C*((voxelsCode s).length+1)^d ∧
        m.Writes 0 (.input (encode (bank s j neg))) k v ∧
        v.Agrees (.input w) ∧ value w = (inputs s j neg).sum := by
  sorry

end IsohedralPolycube.CentroidBanks

namespace IsohedralPolycube.SymbolSweep

noncomputable def glyph {A : Type} [Fintype A] (a : A) : Word :=
  List.replicate ((Fintype.equivFin A) a).val true ++ [false]

noncomputable def encode {A : Type} [Fintype A] (as : List A) : Word := as.flatMap glyph

end IsohedralPolycube.SymbolSweep

namespace IsohedralPolycube.MarkedCopies

open SymbolSweep

inductive Mark (A : Type) where
  | boundary
  | data (a : A) (here : Bool)
  deriving Fintype

def block {A} (left : List A) (a : A) (right : List A) : List (Mark A) :=
  .boundary :: left.map (fun x => .data x false) ++ .data a true :: right.map (fun x => .data x false)

def blocksFrom {A} (left : List A) : List A → List (Mark A)
  | [] => []
  | a::right => block left a right ++ blocksFrom (left++[a]) right
termination_by right => right.length

def copies {A} (xs : List A) := blocksFrom [] xs

theorem marked_writer {A : Type} [Fintype A] :
    PolynomialWriter (encode : List A → Word) (fun xs => encode (copies xs)) := by
  sorry

end IsohedralPolycube.MarkedCopies

namespace IsohedralPolycube.SymbolicCompiler

open Search

structure Position where
  prefix : List Unit
  radius : List Unit
  deriving DecidableEq

def Position.value (p : Position) : ℤ := (p.prefix.length:ℤ) - p.radius.length

def positions {A} (k : ℕ) (xs : List A) : List Position :=
  let marks := xs.flatMap fun _ => List.replicate k ()
  (marks++marks).inits.map fun before => ⟨before,marks⟩

abbrev Shift := Axis → Position

def located (z : Shift) : Z3 := fun j => (z j).value

def allShifts {A} (k : ℕ) (xs : List A) : List Shift :=
  let p := positions k xs
  p.flatMap fun a => p.flatMap fun b => p.map fun c => ![a,b,c]

def atCenter (z : Shift) : Bool :=
  ((z 0).prefix == (z 0).radius) && ((z 1).prefix == (z 1).radius) && ((z 2).prefix == (z 2).radius)

theorem reciprocal_fields (n : ℕ) (h : 0<n) :
    (1/(n:ℚ)).num = 1 ∧ (1/(n:ℚ)).den = n := by
  sorry

theorem positions_values {A} (k : ℕ) (xs : List A) :
    (positions k xs).map Position.value = boundedIntegers (k*xs.length) := by
  sorry

theorem allShifts_values {A} (k : ℕ) (xs : List A) :
    (allShifts k xs).map located = shifts (k*xs.length) := by
  sorry

theorem atCenter_spec (z : Shift) : atCenter z = true ↔ located z = 0 := by
  sorry

end IsohedralPolycube.SymbolicCompiler
