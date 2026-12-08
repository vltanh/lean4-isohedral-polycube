module

public import IsohedralPolycube.Geometry

@[expose] public section

/-! A first-order sentence for the finite search. Variable indices are reused in
separate branches. The action test chooses an integer shift for each
whole-tile equality before quantifying over spatial points. -/
namespace IsohedralPolycube
namespace Search

inductive Term where
  | var (i : ℕ) | const (c : ℚ) | add (a b : Term) | mul (a b : Term)
  deriving Repr
inductive Formula where
  | bot | eq (a b : Term) | le (a b : Term) | neg (f : Formula)
  | conj (f g : Formula) | disj (f g : Formula) | ex (i : ℕ) (f : Formula)
  deriving Repr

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

namespace Term
noncomputable def val (v : ℕ → ℝ) : Term → ℝ
  | .var i => v i | .const c => c | .add a b => val v a + val v b
  | .mul a b => val v a * val v b
end Term

def Formula.TrueAt (v : ℕ → ℝ) : Formula → Prop
  | .bot => False | .eq a b => a.val v = b.val v | .le a b => a.val v ≤ b.val v
  | .neg f => ¬ f.TrueAt v | .conj f g => f.TrueAt v ∧ g.TrueAt v
  | .disj f g => f.TrueAt v ∨ g.TrueAt v | .ex i f => ∃ r : ℝ, f.TrueAt (Function.update v i r)

def allF {α} (xs : List α) (p : α → Formula) : Formula :=
  xs.foldr (fun x f => .conj (p x) f) (.neg .bot)
def anyF {α} (xs : List α) (p : α → Formula) : Formula :=
  xs.foldr (fun x f => .disj (p x) f) .bot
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
  (List.range (2*m+1)).map fun j : ℕ => (j : ℤ) - (m : ℤ)

/-- Explicit cartesian cube of integer offsets. -/
def shifts (m : ℕ) : List Z3 :=
  (boundedIntegers m).flatMap fun a => (boundedIntegers m).flatMap fun b =>
    (boundedIntegers m).map fun c => ![a,b,c]

private theorem uniform_flatMap_length {α β} (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length = k) (xs : List α) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul, Nat.add_comm]

theorem shifts_length (m : ℕ) : (shifts m).length = (2*m+1)^3 := by
  let l := boundedIntegers m
  have h : l.length = 2*m+1 := by simp [l, boundedIntegers]
  have row (a : ℤ) : (l.flatMap fun b => l.map fun c => (![a,b,c] : Z3)).length = l.length*l.length :=
    uniform_flatMap_length _ _ (fun _ => by simp) l
  change (l.flatMap (fun a => l.flatMap (fun b => l.map (fun c => (![a,b,c] : Z3))))).length = _
  rw [uniform_flatMap_length _ _ row, h]
  ring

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

/-- Interpret the explicit bounded integer disjunction in `Search.shifts`. -/
theorem mem_shifts (m : ℕ) (z : Z3) : z ∈ Search.shifts m ↔
    ∀ i : Axis, |z i| ≤ (m : ℤ) := by
  -- The list is the Cartesian cube of all integers between −m and m.
  classical
  have line (a : ℤ) :
      a ∈ (List.range (2*m+1)).map (fun j : ℕ => (j : ℤ) - (m : ℤ)) ↔ |a| ≤ (m : ℤ) := by
    simp only [List.mem_map, abs_le]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' := List.mem_range.mp hj
      omega
    · rintro ⟨hl,hr⟩
      refine ⟨(a + (m : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  constructor
  · intro h
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have ha' := (line a).mp ha
    have hb' := (line b).mp hb
    have hc' := (line c).mp hc
    intro i; fin_cases i <;> assumption
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨z 0,(line _).mpr (h 0),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨z 1,(line _).mpr (h 1),?_⟩
    apply List.mem_map.mpr
    exact ⟨z 2,(line _).mpr (h 2),by ext k; fin_cases k <;> rfl⟩

end IsohedralPolycube
