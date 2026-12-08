module
public import IsohedralPolycube.CoefficientSize

public import IsohedralPolycube.VoxelTapeReader
public import IsohedralPolycube.ShortDivision

@[expose] public section

namespace IsohedralPolycube.CoefficientTable

open Search

/-- Running sums of the three integer coordinates. Build all entries of
the accumulator at each voxel, before continuing with the suffix. -/
def addRows : List Z3 → Z3 → Z3
  | [], acc => acc
  | z :: zs, acc => addRows zs ![acc 0 + z 0, acc 1 + z 1, acc 2 + z 2]

theorem addRows_correct (s : List Z3) (acc : Z3) (j : Axis) :
    addRows s acc j = acc j + (s.map fun z => z j).sum := by
  induction s generalizing acc with
  | nil => simp [addRows]
  | cons z zs ih =>
    rw [addRows, ih]
    fin_cases j <;> simp [add_assoc]

/-- Reduce exactly three rational numbers, one per axis. Translating a
reduced rational by an integer preserves its positive denominator. -/
def centers (s : List Z3) : Axis → ℚ :=
  let t := addRows s 0
  ![ShortDivision.rational (t 0) s.length, ShortDivision.rational (t 1) s.length,
    ShortDivision.rational (t 2) s.length]

theorem centers_correct (s : List Z3) (j : Axis) : centers s j = centroidCoordinate s j := by
  have castSum (i : Axis) : (((s.map fun z => z i).sum : ℤ) : ℚ) =
      (s.map fun z => (z i : ℚ)).sum := by
    induction s with
    | nil => rfl
    | cons a as ih => simp [ih]
  fin_cases j <;> simp [centers,ShortDivision.rational_correct,addRows_correct,Rat.mkRat_eq_div,centroidCoordinate,castSum]

/-- Store each shifted coordinate as its canonical signed numerator and
positive denominator. No per-voxel gcd or rational subtraction is used. -/
def shift (c : ℚ) (z : ℤ) : ℤ × ℕ := (c.num - z * (c.den : ℤ), c.den)

theorem shift_correct (c : ℚ) (z : ℤ) :
    shift c z = ((c-(z:ℚ)).num,(c-(z:ℚ)).den) := by
  have hd := Rat.sub_intCast_den c z
  have num : (c-(z:ℚ)).num = c.num-z*(c.den:ℤ) := by
    apply Rat.intCast_injective
    have h : ∀ r : ℚ, (r.num : ℚ) = r * (r.den : ℚ) := by
      intro r
      have nz : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      exact (div_eq_iff nz).mp r.num_div_den
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,h (c-z),hd,h c]
    ring
  simp only [shift,hd,num]

abbrev Row := Axis → ℤ × ℕ
abbrev Table := List Row

def table (s : List Z3) : Table :=
  let c := centers s
  s.map fun z => ![shift (c 0) (z 0),shift (c 1) (z 1),shift (c 2) (z 2)]

private theorem table_eq (s : List Z3) :
    table s = s.map (fun z j =>
      ((centroidCoordinate s j-(z j:ℚ)).num,(centroidCoordinate s j-(z j:ℚ)).den)) := by
  apply List.map_congr_left
  intro z _
  funext j
  fin_cases j <;> simp [shift_correct,centers_correct]

/-- Each numerator and denominator is stored once, using the same
self-framed signed and unsigned fields as the voxel tape reader. -/
def rowWord (t : Row) : Word := axes.flatMap fun j =>
  VoxelTape.signed (t j).1 ++ VoxelTape.digits (bits (t j).2)

def tableWord (t : Table) : Word := VoxelTape.digits (bits t.length) ++ t.flatMap rowWord

private theorem digits_length (w : Word) : (VoxelTape.digits w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons d ds ih => simp [VoxelTape.digits,ih]; omega

theorem tableWord_length (s : List Z3) :
    (tableWord (table s)).length ≤ 1 + 2*(bits s.length).length +
      3*s.length*(6*(voxelsCode s).length+7) := by
  rw [table_eq]
  let f := fun (z : Z3) (j : Axis) => centroidCoordinate s j - (z j : ℚ)
  let mk := fun (z : Z3) (j : Axis) => ((f z j).num,(f z j).den)
  let B := 6*(voxelsCode s).length+7
  have part (z : Z3) (hz : z ∈ s) (j : Axis) :
      (VoxelTape.signed (mk z j).1 ++ VoxelTape.digits (bits (mk z j).2)).length ≤ B := by
    have h := centered_coefficient_code_length s z hz j
    rw [termCode_const_length] at h
    simp [mk, f, B, VoxelTape.signed, digits_length] at h ⊢
    omega
  have row (z) (hz : z ∈ s) : (rowWord (mk z)).length ≤ 3*B := by
    have a := part z hz 0
    have b := part z hz 1
    have c := part z hz 2
    simp only [rowWord,axes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append] at *
    omega
  have rows (xs : List Z3) (hx : ∀ z ∈ xs, z ∈ s) :
      ((xs.map mk).flatMap rowWord).length ≤ 3*xs.length*B := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have a := row x (hx x (by simp))
      have b := ih (fun z hz => hx z (by simp [hz]))
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons]
      calc
        _ ≤ 3*B + 3*xs.length*B := Nat.add_le_add a b
        _ = _ := by ring
  have whole := rows s (fun _ h => h)
  change (tableWord (s.map mk)).length ≤ _
  simp only [tableWord,List.length_append,List.length_map,digits_length]
  dsimp only [B] at whole
  omega

/-- Input-dependent fields in a membership formula are taken from the
coefficient table. Other search templates use just the number of rows. -/
def member (t : Table) (openCube : Bool) (x : Vec) :=
  anyF t fun r => allF axes fun j =>
    let y := Term.add (x j) (.const (mkRat (r j).1 (r j).2))
    if openCube then both (ltF (.const (-1/2)) y) (ltF y (.const (1/2)))
    else both (.le (.const (-1/2)) y) (.le y (.const (1/2)))

private theorem any_map {A B} (g : A → B) (p : B → Formula) (xs : List A) :
    anyF (xs.map g) p = anyF xs (fun x => p (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change Formula.disj _ (anyF (xs.map g) p) = _; rw [ih]; rfl

theorem member_correct (s : List Z3) (openCube : Bool) (x : Vec) :
    member (table s) openCube x = Search.member s openCube x := by
  rw [member,table_eq,any_map]
  simp only [Rat.mkRat_self,Search.member]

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

theorem instantiate_correct (s : List Z3) : instantiate (table s) = Search.sentence s := by
  have len : (table s).length = s.length := by simp [table]
  simp only [instantiate,Search.sentence,branch,Search.branch,len,cover,coverTest,pack,packTest,
    action,actionTest,tile,tileAt,member_correct]

theorem compilerBound_of_table_writers
    (prepare : PolynomialWriter VoxelTape.records (fun s => tableWord (table s)))
    (expand : PolynomialWriter (fun s => tableWord (table s))
      (fun s => FieldTape.treeTape (instantiate (table s)))) : CompilerBound := by
  intro bounds test decision
  have serial : PolynomialWriter (fun f : BoundedFormula => FieldTape.treeTape f.val)
      (fun f : BoundedFormula => formulaCode f.val) := by
    obtain ⟨m,C,k,h⟩ := FieldTape.formula_writer
    exact ⟨m,C,k,fun f => h f.val⟩
  have d₁ := binaryPolytime_precompose (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun f : BoundedFormula => formulaCode f.val) id test serial decision
  have expand' : PolynomialWriter (fun s => tableWord (table s))
      (fun s => FieldTape.treeTape (Search.sentence s)) := by
    simpa only [instantiate_correct] using expand
  have d₂ := binaryPolytime_precompose (fun s => tableWord (table s))
    (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun s => ⟨Search.sentence s,bounds s⟩) test expand' d₁
  have d₃ := binaryPolytime_precompose VoxelTape.records (fun s => tableWord (table s)) id _ prepare d₂
  exact binaryPolytime_precompose voxelsCode VoxelTape.records id _ VoxelTape.records_writer d₃

end IsohedralPolycube.CoefficientTable
