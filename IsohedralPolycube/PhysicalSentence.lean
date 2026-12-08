module

public import IsohedralPolycube.PhysicalTerms

@[expose] public section

noncomputable section
namespace IsohedralPolycube.PhysicalSentence

open TemplateProgram TemplateSyntax PhysicalTerms PhysicalSource BlockLoops Search

abbrev V (A : Type) := Axis → TermP A
abbrev M (A : Type) := Axis → Axis → TermP A

def vec {A} (x : Vec) : V A := fun j => .fixed (x j)
def matrix {A} (x : Mat) : M A := fun i j => .fixed (x i j)

def dotP {A} (x y : V A) : TermP A :=
  ((x 0).mul (y 0)).add (((x 1).mul (y 1)).add ((x 2).mul (y 2)))

def actP {A} (m : M A) (x : V A) : V A := fun i => dotP (m i) x
def diff {A} (x y : V A) : V A := fun j => (x j).sub (y j)
def undo {A} (i : ℕ) (x : V A) : V A :=
  actP (matrix (tr (rotVars i))) (diff x (vec (offsetVars i)))
def eqVec {A} (x y : V A) : FormP A := .allFixed axes fun j => .eq (x j) (y j)

/-- Clearing the positive voxel-count denominator keeps every data-dependent
coefficient in the language of signed integer field copies and finite sums. -/
def member {A} (read : A → Cell) (openCube : Bool) (x : V A) : FormP A :=
  let rr : A×Bool → Cell := read ∘ Prod.fst
  let n := count rr
  FormP.any (picked (row ∘ read)) (.allFixed axes fun j =>
    let centered := (sumCoordinates rr j).sub (n.mul (coordinate rr Prod.snd j))
    let y := (n.mul ((x j).pull Prod.fst)).add centered
    let lo := n.mul (.fixed (.const (-1/2)))
    let hi := n.mul (.fixed (.const (1/2)))
    if openCube then (FormP.lt lo y).and (.lt y hi)
    else (FormP.le lo y).and (.le y hi))

def tile {A} (read : A → Cell) (i : ℕ) (z : V A) (o : Bool) (x : V A) : FormP A :=
  member read o (undo i (diff x (actP (matrix basisVars) z)))

abbrev Triple (A : Type) := ((A×Bool)×Bool)×Bool
def forget {A} (z : Triple A) := z.1.1.1

def grid {A} (read : A → Cell) (w : List A) : List (List (Triple A)) :=
  (positions (picked (shift ∘ read)) w).flatMap fun u =>
  (positions (picked (fun p => shift (read p.1))) u).flatMap fun v =>
  positions (picked (fun p => shift (read p.1.1))) v

theorem flatten {A} (read : A → Cell) {f : List (Triple A) → Word} (p : Printable f) :
    Printable (fun xs => (grid read xs).flatMap f) := by
  have one {B : Type} (g : B → Bool) {f : List (B×Bool) → Word} (hf : Printable f) :
      Printable (fun xs => (positions (picked g) xs).flatMap f) := by
    have eq (ys : List (List (B×Bool))) :
        (ys.filter (picked g).apply).flatMap f =
        ys.flatMap (fun y => if (picked g).apply y then f y else []) := by
      induction ys with
      | nil => rfl
      | cons a ys ih => cases e : (picked g).apply a <;> simp [e,ih,List.flatMap_cons]
    simpa only [positions,eq] using Printable.each (Printable.guard (picked g) hf)
  simpa only [grid,List.flatMap_assoc] using one (shift ∘ read)
    (one (fun p => shift (read p.1)) (one (fun p => shift (read p.1.1)) p))

/-- Keep the exact right-associated connective structure of the cartesian
cube. Nested disjunctions would insert extra Boolean leaves between rows. -/
def gridFold {A} (read : A → Cell) (isAll : Bool) (p : FormP (Triple A)) : FormP A :=
  let op := if isAll then Formula.conj else Formula.disj
  let tail := if isAll then Formula.neg .bot else .bot
  let tag := natCode (if isAll then 4 else 5)
  ⟨fun w => (grid read w).foldr (fun x f => op (p.tree x) f) tail,by
    have h := (flatten read ((Printable.constant tag).append p.prints)).append
      (Printable.constant (formulaCode tail))
    have eq (xs : List (List (Triple A))) :
        formulaCode (xs.foldr (fun x f => op (p.tree x) f) tail) =
        xs.flatMap (fun x => tag ++ formulaCode (p.tree x)) ++ formulaCode tail := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        cases isAll <;> simp [op, tag] at ih <;>
          simp [op, tag, formulaCode, List.flatMap_cons, ih, List.append_assoc]
    simpa only [eq] using h⟩

def axisSelect {A} (j : Axis) : Triple A → Bool := fun p =>
  (![p.1.1.2,p.1.2,p.2] : Axis → Bool) j

def shiftsP {A} (read : A → Cell) : V (Triple A) := fun j =>
  displacement (read ∘ forget) (axisSelect j)

def origin {A} (read : A → Cell) (j : Axis) :=
  PhysicalTerms.any (fun p => axisSelect j p && zeroMark (read (forget p)))

def allZero {A} (read : A → Cell) :=
  zip (zip (origin read 0) (origin read 1) (·&&·)) (origin read 2) (·&&·)

def cover {A} (read : A → Cell) (q : ℕ) : FormP A :=
  FormP.point (pointStart q) ((FormP.fixed (cellTest (testPoint q))).imp
    (.anyFixed (List.range q) fun i =>
      gridFold read false (tile (read ∘ forget) i (shiftsP read) false (vec (testPoint q)))))

def pack {A} (read : A → Cell) (q : ℕ) : FormP A :=
  .allFixed (List.range q) fun i => .allFixed (List.range q) fun j =>
  let rr := read ∘ forget
  let test := FormP.point (pointStart q)
    (((tile rr i (vec zeroV) true (vec (testPoint q))).and
      (tile rr j (shiftsP read) true (vec (testPoint q)))).neg)
  gridFold read true (if i=j then .choose (allZero read) (.fixed (.neg .bot)) test else test)

def lattice {A} (read : A → Cell) (q : ℕ) : FormP A :=
  .allFixed (List.range q) fun i => .allFixed axes fun k =>
    gridFold read false (eqVec (vec (act (rotVars i) (tr basisVars k)))
      (actP (matrix basisVars) (shiftsP read)))

def action {A} (read : A → Cell) (q : ℕ) : FormP A :=
  .allFixed (List.range q) fun i => .anyFixed (List.range q).permutations fun π =>
  .allFixed (List.range q) fun j =>
    let k := π[j]?.getD 0
    if k<q then gridFold read false (FormP.point (pointStart q)
      ((member (read ∘ forget) false (undo j (undo i (vec (testPoint q))))).iff
       (tile (read ∘ forget) k (shiftsP read) false (vec (testPoint q)))))
    else .fixed .bot

def branch {A} (read : A → Cell) (q : ℕ) : FormP A :=
  let n := count read
  let bc := fun (k : ℚ) => (TermP.fixed (.const k)).mul n
  let bound := fun k => (bc k).mul (bc k)
  let det := bc q
  let frob := (FormP.le (.fixed (sum3 fun i => dot (basisVars i) (basisVars i)))
    (bound 1000)).and (.fixed (Search.frobenius inverseVars 10))
  let determinant := (FormP.eq (.fixed (det3 basisVars)) det).or
    (.eq (.fixed (det3 basisVars)) ((TermP.fixed (.const (-1))).mul det))
  let rigid := fun i => (FormP.fixed (eqId (tr (rotVars i)) (rotVars i))).and
    (.le (.fixed (dot (offsetVars i) (offsetVars i))) (bound 2000))
  let tests := [FormP.fixed (eqId inverseVars basisVars),frob,determinant,FormP.fixed baseTest,
    FormP.allFixed (List.range q) rigid,cover read q,pack read q,lattice read q,action read q]
  FormP.binds (List.range (pointStart q)) (FormP.allFixed tests id)

def template : FormP Cell := .anyFixed (List.range 48) fun j => branch id (j+1)
def sentence (s : List Z3) := template.tree (cells s)

/-- One ordinary binary single-tape writer with a uniform polynomial clock.
The 48-way group bound and loop depth are fixed before seeing the input. -/
theorem sentence_writer : PolynomialWriter voxelsCode (fun s => formulaCode (sentence s)) :=
  template.prints.writer voxelsCode cells (fun s => by simp [cells]) cells_writer

end IsohedralPolycube.PhysicalSentence
