import IsohedralPolycube.Geometry

/-! A first-order sentence for the finite search. Variable indices are reused in
separate branches. The universal point variables are bound INSIDE the integer
shift disjunction when testing whether two whole tiles coincide. -/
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
def val (v : ℕ → ℝ) : Term → ℝ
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
private def axes : List Axis := [0,1,2]
private def sum3 (v : Vec) := Term.add (v 0) (.add (v 1) (v 2))
private def dot (u v : Vec) := sum3 fun k => .mul (u k) (v k)
private def addV (u v : Vec) : Vec := fun k => .add (u k) (v k)
private def subV (u v : Vec) : Vec := fun k => sub (u k) (v k)
private def act (a : Mat) (x : Vec) : Vec := fun k => dot (a k) x
private def tr (a : Mat) : Mat := fun i j => a j i
private def eqV (u v : Vec) := allF axes fun k => .eq (u k) (v k)
private def eqId (a b : Mat) := allF axes fun i => allF axes fun j =>
  .eq (dot (a i) (tr b j)) (.const (if i = j then 1 else 0))
private def zeroV : Vec := fun _ => .const 0
private def box (x : Vec) (r : ℚ) := allF axes fun i => both (.le (.const (-r)) (x i)) (.le (x i) (.const r))
private def matAt (k : ℕ) : Mat := fun i j => .var (k+3*i.val+j.val)
private def vecAt (k : ℕ) : Vec := fun i => .var (k+i.val)
private def integerV (z : Z3) : Vec := fun i => .const (z i)
private def allPoint (base : ℕ) (f : Formula) := Formula.neg
  (((List.range 3).map (base+·)).foldr Formula.ex (.neg f))
private def frobenius (a : Mat) (r : ℚ) := Formula.le
  (sum3 fun i => dot (a i) (a i)) (.const (r*r))

/-- Explicit list of integral vectors. Its length is `(2*m+1)^3`. -/
def shifts (m : ℕ) : List Z3 := Id.run do
  let ints := (List.range (2*m+1)).map fun j => (j : ℤ)-(m : ℤ)
  return ints.flatMap fun a => ints.flatMap fun b => ints.map fun c => ![a,b,c]

/-- Use the same centre as the mathematical shape. Open cube interiors suffice
for the intersection test, while coverage and whole-tile equality use closed cubes. -/
private def member (s : List Z3) (openCube : Bool) (x : Vec) :=
  let n : ℚ := s.length
  let c : Axis → ℚ := fun j => ((s.map (fun z => (z j : ℚ))).sum)/n
  anyF s fun z => allF axes fun j =>
    let y := Term.add (x j) (.const (c j - (z j : ℚ)))
    if openCube then both (ltF (.const (-1/2)) y) (ltF y (.const (1/2)))
    else both (.le (.const (-1/2)) y) (.le y (.const (1/2)))

private def det3 (a : Mat) : Term :=
  let minor (i j : Axis) := sub (.mul (a 1 i) (a 2 j)) (.mul (a 1 j) (a 2 i))
  .add (sub (.mul (a 0 0) (minor 1 2)) (.mul (a 0 1) (minor 0 2))) (.mul (a 0 2) (minor 0 1))

/-- q is the number of explicitly placed lattice-orbit representatives.
Positions are real and the matrices range over O(3), including reflections. -/
def branch (s : List Z3) (q : ℕ) : Formula := Id.run do
  let n := s.length
  let m := 200000*n
  let sh := shifts m
  let I := List.range q
  let B := matAt 0
  let E := matAt 9
  let Q (i : ℕ) := matAt (18+12*i)
  let t (i : ℕ) := vecAt (27+12*i)
  let top := 18+12*q
  let x := vecAt top
  let unplace (i : ℕ) (x : Vec) := act (tr (Q i)) (subV x (t i))
  let tileAt (i : ℕ) (z : Z3) (openCube : Bool) (y : Vec) :=
    member s openCube (unplace i (subV y (act B (integerV z))))
  let parallelepiped := allF axes fun j => both (.le (.const 0) (act E x j)) (ltF (act E x j) (.const 1))
  let size : ℚ := q*n
  let detOK := Formula.disj (.eq (det3 B) (.const size)) (.eq (det3 B) (.const (-size)))
  let radii := both (frobenius B (1000*n)) (frobenius E 10)
  let base := both (eqV (t 0) zeroV) (allF axes fun i => allF axes fun j =>
    .eq (Q 0 i j) (.const (if i=j then 1 else 0)))
  let ortho := allF I fun i => both (eqId (tr (Q i)) (Q i))
    (.le (dot (t i) (t i)) (.const ((2000*(n:ℚ))^2)))
  let cover := allPoint top (implies parallelepiped (anyF I fun i => anyF sh fun z => tileAt i z false x))
  let pack := allF I fun i => allF I fun j => allF sh fun z =>
    if i=j ∧ z=0 then .neg .bot else allPoint top (.neg (both (tileAt i 0 true x) (tileAt j z true x)))
  let normL := allF I fun i => allF axes fun k => anyF sh fun z =>
    eqV (act (Q i) (tr B k)) (act B (integerV z))
  let action := allF I fun i => anyF I.permutations fun π => allF I fun j =>
    let k := π[j]?.getD 0
    anyF sh fun z => allPoint top (iffF (member s false (unplace j (unplace i x))) (tileAt k z false x))
  let body := allF [eqId E B, radii, detOK, base, ortho, cover, pack, normL, action] id
  return (List.range top).foldr Formula.ex body

def sentence (s : List Z3) := anyF (List.range 48) fun j => branch s (j+1)

theorem anyF_spec {α} (xs : List α) (p : α → Formula) (v) :
    (anyF xs p).TrueAt v ↔ ∃ x ∈ xs, (p x).TrueAt v := by
  induction xs with
  | nil => simp [anyF, Formula.TrueAt]
  | cons x xs ih =>
    change (p x).TrueAt v ∨ (anyF xs p).TrueAt v ↔ _
    simp [ih]

theorem allF_spec {α} (xs : List α) (p : α → Formula) (v) :
    (allF xs p).TrueAt v ↔ ∀ x ∈ xs, (p x).TrueAt v := by
  induction xs with
  | nil => simp [allF, Formula.TrueAt]
  | cons x xs ih =>
    change (p x).TrueAt v ∧ (allF xs p).TrueAt v ↔ _
    simp [ih]

end Search
end IsohedralPolycube
