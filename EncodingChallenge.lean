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

abbrev Axis := Fin 3
abbrev Z3 := Axis → ℤ

namespace Search
inductive Term where
  | var (i : ℕ) | const (c : ℚ) | add (a b : Term) | mul (a b : Term)
  deriving Repr
inductive Formula where
  | bot | eq (a b : Term) | le (a b : Term) | neg (f : Formula)
  | conj (f g : Formula) | disj (f g : Formula) | ex (i : ℕ) (f : Formula)
  deriving Repr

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

/-- Explicit cartesian cube of integer offsets. -/
def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

/-- Use the same centre as the mathematical shape. Open cube interiors suffice
for the intersection test, while coverage and whole-tile equality use closed cubes. -/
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

/-- q is the number of explicitly placed lattice-orbit representatives.
Positions are real and the matrices range over O(3), including reflections. -/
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

/-- The constructed sentences use variable IDs ≤596, polynomial degree ≤10,
and at most 597 nested quantifiers, including the three shared test coordinates. -/
theorem syntax_bounds (s : List Z3) : (sentence s).maxVar ≤ 596 ∧
    (sentence s).degree ≤ 10 ∧ (sentence s).depth ≤ 597 := by
  sorry

theorem shifts_length (m : ℕ) : (shifts m).length = (2*m+1)^3 := by
  sorry

end Search
end IsohedralPolycube
