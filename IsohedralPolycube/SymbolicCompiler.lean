module

public import IsohedralPolycube.VoxelTapeReader

@[expose] public section

namespace IsohedralPolycube.SymbolicCompiler

open Search

/-- A replacement term, its original search term, and the three data
needed to transfer bounded real truth. Proof fields are erased. -/
structure T where
  output : Term
  original : Term
  val : ∀ v, output.val v = original.val v
  vars : output.maxVar = original.maxVar
  deg : output.degree = original.degree

structure F where
  output : Formula
  original : Formula
  truth : ∀ v, output.TrueAt v ↔ original.TrueAt v
  vars : output.maxVar = original.maxVar
  deg : output.degree = original.degree
  depth : output.depth = original.depth

private def literal (t : Term) : T := ⟨t,t,fun _ => rfl,rfl,rfl⟩
private def fixed (f : Formula) : F := ⟨f,f,fun _ => Iff.rfl,rfl,rfl,rfl⟩

private def plus (a b : T) : T :=
  ⟨.add a.output b.output,.add a.original b.original,
    fun v => congrArg₂ (·+·) (a.val v) (b.val v),
    congrArg₂ max a.vars b.vars,congrArg₂ max a.deg b.deg⟩

private def times (a b : T) : T :=
  ⟨.mul a.output b.output,.mul a.original b.original,
    fun v => congrArg₂ (·*·) (a.val v) (b.val v),
    congrArg₂ max a.vars b.vars,congrArg₂ (·+·) a.deg b.deg⟩

private def minus (a b : T) := plus a (times (literal (.const (-1))) b)

private def equal (a b : T) : F :=
  ⟨.eq a.output b.output,.eq a.original b.original,
    fun v => by simp only [Formula.TrueAt,a.val,b.val],
    congrArg₂ max a.vars b.vars,congrArg₂ max a.deg b.deg,rfl⟩

private def le (a b : T) : F :=
  ⟨.le a.output b.output,.le a.original b.original,
    fun v => by simp only [Formula.TrueAt,a.val,b.val],
    congrArg₂ max a.vars b.vars,congrArg₂ max a.deg b.deg,rfl⟩

private def neg (f : F) : F :=
  ⟨.neg f.output,.neg f.original,fun v => not_congr (f.truth v),f.vars,f.deg,f.depth⟩

private def conj (f g : F) : F :=
  ⟨.conj f.output g.output,.conj f.original g.original,
    fun v => and_congr (f.truth v) (g.truth v),
    congrArg₂ max f.vars g.vars,congrArg₂ max f.deg g.deg,congrArg₂ max f.depth g.depth⟩

private def disj (f g : F) : F :=
  ⟨.disj f.output g.output,.disj f.original g.original,
    fun v => or_congr (f.truth v) (g.truth v),
    congrArg₂ max f.vars g.vars,congrArg₂ max f.deg g.deg,congrArg₂ max f.depth g.depth⟩

private def ex (i : ℕ) (f : F) : F :=
  ⟨.ex i f.output,.ex i f.original,fun v => exists_congr (fun x => f.truth (Function.update v i x)),
    congrArg (max i) f.vars,f.deg,congrArg (·+1) f.depth⟩

private def all {A} (xs : List A) (p : A → F) := xs.foldr (fun x f => conj (p x) f) (fixed (.neg .bot))
private def any {A} (xs : List A) (p : A → F) := xs.foldr (fun x f => disj (p x) f) (fixed .bot)
private def binds (xs : List ℕ) (f : F) := xs.foldr ex f
private def point (base : ℕ) (f : F) := neg (binds ((List.range 3).map (base+·)) (neg f))
private def impl (a b : F) := disj (neg a) b
private def bi (a b : F) := conj (impl a b) (impl b a)
private def lt (a b : T) := neg (le b a)

@[simp] private theorem oldAll {A} (xs : List A) (p : A → F) :
    (all xs p).original = allF xs fun x => (p x).original := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Formula.conj (p a).original) ih

@[simp] private theorem oldAny {A} (xs : List A) (p : A → F) :
    (any xs p).original = anyF xs fun x => (p x).original := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Formula.disj (p a).original) ih

@[simp] private theorem oldBinds (xs : List ℕ) (f : F) :
    (binds xs f).original = xs.foldr Formula.ex f.original := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Formula.ex a) ih

/-- A closed expression whose value is r under every real assignment,
with no variable index or positive formal degree. -/
structure Number (r : ℚ) where
  expr : Term
  val : ∀ v, expr.val v = (r : ℝ)
  vars : expr.maxVar = 0
  deg : expr.degree = 0

private def number {r} (e : Number r) : T := ⟨e.expr,.const r,e.val,e.vars,e.deg⟩
private def atom (r : ℚ) : Number r := ⟨.const r,fun _ => rfl,rfl,rfl⟩
private def addN {r s} (x : Number r) (y : Number s) : Number (r+s) :=
  ⟨.add x.expr y.expr,fun v => by simp [Term.val,x.val,y.val],
    by simp [Term.maxVar,x.vars,y.vars],by simp [Term.degree,x.deg,y.deg]⟩
private def mulN {r s} (x : Number r) (y : Number s) : Number (r*s) :=
  ⟨.mul x.expr y.expr,fun v => by simp [Term.val,x.val,y.val],
    by simp [Term.maxVar,x.vars,y.vars],by simp [Term.degree,x.deg,y.deg]⟩
private def castN {r s : ℚ} (h : r=s) (x : Number r) : Number s :=
  ⟨x.expr,by simpa only [← h] using x.val,x.vars,x.deg⟩
private def negN {r} (x : Number r) : Number (-r) := castN (neg_one_mul r) (mulN (atom (-1)) x)
private def subN {r s} (x : Number r) (y : Number s) : Number (r-s) :=
  castN (sub_eq_add_neg r s).symm (addN x (negN y))

/-- Unary constants used for counts and lattice shifts. Their emitted
constructors depend only on a bounded loop, without binary arithmetic. -/
def tally : (n : ℕ) → Number (n : ℚ)
  | 0 => atom 0
  | n+1 => castN (by push_cast; ring) (addN (atom 1) (tally n))

def integer (z : ℤ) : Number (z : ℚ) :=
  match z with
  | .ofNat n => tally n
  | .negSucc n => castN (by push_cast; ring) (negN (tally (n+1)))

private def scaledSquare (k : ℚ) (n : ℕ) : Number ((k*n)^2) :=
  castN (pow_two _).symm (mulN (mulN (atom k) (tally n)) (mulN (atom k) (tally n)))

private def sumRows (s : List Z3) (j : Axis) : Number ((s.map fun z => (z j : ℚ)).sum) :=
  match s with
  | [] => atom 0
  | z::zs => addN (atom (z j)) (sumRows zs j)

/-- All unbounded coordinate magnitudes occur as original signed integer
literals. The single reciprocal is zero at n=0 and has numerator one
and the original count as denominator for every nonempty input. -/
def center (s : List Z3) (j : Axis) : Number (centroidCoordinate s j) :=
  castN (by simp [centroidCoordinate,div_eq_mul_inv])
    (mulN (sumRows s j) (atom (1/(s.length:ℚ))))

/-- The reciprocal literal needs only the original count digits on a
nonempty input. There is no gcd or division on any coordinate payload. -/
theorem reciprocal_fields (n : ℕ) (h : 0<n) :
    (1/(n:ℚ)).num = 1 ∧ (1/(n:ℚ)).den = n := by
  rw [one_div]
  exact ⟨Rat.inv_natCast_num_of_pos h,Rat.inv_natCast_den_of_pos h⟩

/-- A shift coordinate is described by two unary lists. The growing
Cartesian loops traverse marked prefixes of two copies of the radius
list. Each original input voxel contributes a fixed-size block. -/
structure Position where
  prefix : List Unit
  radius : List Unit
  deriving DecidableEq

def Position.value (p : Position) : ℤ := (p.prefix.length:ℤ) - p.radius.length

private def units : (l : List Unit) → Number (l.length : ℚ)
  | [] => atom 0
  | _::l => castN (by push_cast; ring) (addN (atom 1) (units l))

private def Position.closed (p : Position) : Number (p.value : ℚ) :=
  castN (by simp [Position.value]) (subN (units p.prefix) (units p.radius))

def positions {A} (k : ℕ) (xs : List A) : List Position :=
  let marks := xs.flatMap fun _ => List.replicate k ()
  (marks++marks).inits.map fun before => ⟨before,marks⟩

theorem positions_values {A} (k : ℕ) (xs : List A) :
    (positions k xs).map Position.value = boundedIntegers (k*xs.length) := by
  let u := xs.flatMap fun _ => List.replicate k ()
  have size (ys : List A) : (ys.flatMap fun _ => List.replicate k ()).length = k*ys.length := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp [List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm]
  have hu : u.length=k*xs.length := size xs
  change (((u++u).inits.map (fun before => Position.mk before u)).map Position.value) = _
  apply List.ext_getElem
  · simp [boundedIntegers,hu]; omega
  · intro i hi hj
    have lt : i ≤ (u++u).length := by simpa using hi
    simp [boundedIntegers,List.getElem_inits,List.length_take,min_eq_left lt,Position.value,hu]

abbrev Shift := Axis → Position
def located (z : Shift) : Z3 := fun j => (z j).value

def allShifts {A} (k : ℕ) (xs : List A) : List Shift :=
  let p := positions k xs
  p.flatMap fun a => p.flatMap fun b => p.map fun c => ![a,b,c]

theorem allShifts_values {A} (k : ℕ) (xs : List A) :
    (allShifts k xs).map located = shifts (k*xs.length) := by
  have eta (a b c : Position) : located (![a,b,c] : Shift) = ![a.value,b.value,c.value] := by
    funext j
    fin_cases j <;> rfl
  rw [shifts,← positions_values k xs]
  simp [allShifts,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,eta]

private def central : Shift := fun _ => ⟨[],[]⟩

/-- All axes can compare their unary prefix with the shared radius,
without calculating a signed offset. -/
def atCenter (z : Shift) : Bool :=
  ((z 0).prefix == (z 0).radius) && ((z 1).prefix == (z 1).radius) && ((z 2).prefix == (z 2).radius)

private theorem units_eq (u v : List Unit) : u=v ↔ u.length=v.length := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply List.ext_getElem h
    intros
    exact Subsingleton.elim _ _

theorem atCenter_spec (z : Shift) : atCenter z = true ↔ located z = 0 := by
  simp only [atCenter,Bool.and_eq_true,beq_iff_eq,units_eq]
  constructor
  · rintro ⟨⟨x,y⟩,t⟩
    funext j
    fin_cases j <;> simp [located,Position.value,x,y,t]
  · intro h
    have eq (j : Axis) := congrFun h j
    have zero (j : Axis) : (z j).prefix.length = (z j).radius.length := by
      have h₀ : ((z j).prefix.length:ℤ) - (z j).radius.length = 0 := eq j
      omega
    exact ⟨⟨zero 0,zero 1⟩,zero 2⟩

private abbrev V := Axis → T
private abbrev M := Axis → Axis → T
private def vLit (x : Vec) : V := fun i => literal (x i)
private def mLit (a : Mat) : M := fun i j => literal (a i j)
private def dotT (x y : V) := plus (times (x 0) (y 0)) (plus (times (x 1) (y 1)) (times (x 2) (y 2)))
private def mv (a : M) (x : V) : V := fun i => dotT (a i) x
private def diff (x y : V) : V := fun i => minus (x i) (y i)
private def undo (i : ℕ) (x : V) := mv (mLit (tr (rotVars i))) (diff x (vLit (offsetVars i)))
private def offset (z : Shift) : V := fun i => number (z i).closed
private def sameV (x y : V) := all axes fun j => equal (x j) (y j)

private def memberF (s : List Z3) (o : Bool) (x : V) := any s fun z => all axes fun j =>
  let y := plus (x j) (number (subN (center s j) (atom (z j))))
  if o then conj (lt (literal (.const (-1/2))) y) (lt y (literal (.const (1/2))))
  else conj (le (literal (.const (-1/2))) y) (le y (literal (.const (1/2))))

private def tileF (s : List Z3) (i : ℕ) (z : Shift) (o : Bool) (y : V) :=
  memberF s o (undo i (diff y (mv (mLit basisVars) (offset z))))

private def coverF (s : List Z3) (q : ℕ) (sh : List Shift) :=
  point (pointStart q) (impl (fixed (cellTest (testPoint q))) (any (List.range q) fun i =>
    any sh fun z => tileF s i z false (vLit (testPoint q))))

private def packF (s : List Z3) (q : ℕ) (sh : List Shift) :=
  all (List.range q) fun i => all (List.range q) fun j => all sh fun z =>
  if i=j ∧ atCenter z then fixed (.neg .bot) else point (pointStart q)
    (neg (conj (tileF s i central true (vLit (testPoint q))) (tileF s j z true (vLit (testPoint q)))))

private def latticeF (q : ℕ) (sh : List Shift) := all (List.range q) fun i =>
  all axes fun k => any sh fun z =>
    sameV (vLit (act (rotVars i) (tr basisVars k))) (mv (mLit basisVars) (offset z))

private def actionF (s : List Z3) (q : ℕ) (sh : List Shift) :=
  all (List.range q) fun i => any (List.range q).permutations fun π => all (List.range q) fun j =>
  let k := π[j]?.getD 0
  if k<q then any sh fun z => point (pointStart q)
    (bi (memberF s false (undo j (undo i (vLit (testPoint q)))))
      (tileF s k z false (vLit (testPoint q))))
  else fixed .bot

private def branchF (s : List Z3) (q : ℕ) :=
  let n := s.length
  let sh := allShifts 200000 s
  let determinant := mulN (atom q) (tally n)
  let frob := conj
    (le (literal (sum3 fun i => dot (basisVars i) (basisVars i))) (number (scaledSquare 1000 n)))
    (fixed (frobenius inverseVars 10))
  let det := disj (equal (literal (det3 basisVars)) (number determinant))
    (equal (literal (det3 basisVars)) (number (negN determinant)))
  let rigid := fun i => conj (fixed (eqId (tr (rotVars i)) (rotVars i)))
    (le (literal (dot (offsetVars i) (offsetVars i))) (number (scaledSquare 2000 n)))
  let tests := [fixed (eqId inverseVars basisVars),frob,det,fixed baseTest,all (List.range q) rigid,
    coverF s q sh,packF s q sh,latticeF q sh,actionF s q sh]
  binds (List.range (pointStart q)) (all tests id)

private def paired (s : List Z3) := any (List.range 48) fun j => branchF s (j+1)
def sentence (s : List Z3) : Formula := (paired s).output

private def oldV (x : V) : Vec := fun j => (x j).original

@[simp] private theorem old_vlit (x : Vec) : oldV (vLit x) = x := rfl
@[simp] private theorem old_undo (i : ℕ) (x : V) : oldV (undo i x) = unplace i (oldV x) := rfl

@[simp] private theorem old_member (s : List Z3) (o : Bool) (x : V) :
    (memberF s o x).original = Search.member s o (oldV x) := by
  cases o <;> simp only [memberF,Search.member,oldAll,oldAny] <;> rfl

@[simp] private theorem old_tile (s : List Z3) (i : ℕ) (z : Shift) (o : Bool) (y : V) :
    (tileF s i z o y).original = tileAt s i (located z) o (oldV y) := by
  rw [tileF,old_member]
  rfl

@[simp] private theorem old_point (n : ℕ) (f : F) :
    (point n f).original = allPoint n f.original := by
  change Formula.neg (binds _ (neg f)).original = _
  rw [oldBinds]
  rfl

@[simp] private theorem old_impl (f g : F) : (impl f g).original = implies f.original g.original := rfl
@[simp] private theorem old_bi (f g : F) : (bi f g).original = iffF f.original g.original := rfl
@[simp] private theorem old_neg (f : F) : (neg f).original = .neg f.original := rfl
@[simp] private theorem old_conj (f g : F) : (conj f g).original = .conj f.original g.original := rfl
@[simp] private theorem old_fixed (f : Formula) : (fixed f).original = f := rfl
@[simp] private theorem old_eqV (x y : V) : (sameV x y).original = eqV (oldV x) (oldV y) :=
  oldAll _ _

private theorem all_map {A B} (g : A → B) (p : B → Formula) (xs : List A) :
    allF (xs.map g) p = allF xs (fun x => p (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Formula.conj (p (g x))) ih

private theorem any_map {A B} (g : A → B) (p : B → Formula) (xs : List A) :
    anyF (xs.map g) p = anyF xs (fun x => p (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Formula.disj (p (g x))) ih

private theorem old_cover (s q sh) : (coverF s q sh).original = coverTest s q (sh.map located) := by
  simp only [coverF,coverTest,any_map,old_point,old_impl,oldAny,old_tile,old_fixed,old_vlit]

private theorem old_pack (s q sh) : (packF s q sh).original = packTest s q (sh.map located) := by
  simp only [packF,packTest,all_map,atCenter_spec,show located central = 0 from rfl,oldAll,apply_ite,old_point,old_neg,old_conj,old_tile,old_fixed,old_vlit,both]

private theorem old_lattice (q sh) : (latticeF q sh).original = latticeTest q (sh.map located) := by
  simp only [latticeF,latticeTest,any_map,oldAll,oldAny,old_eqV,old_vlit] <;> rfl

private theorem old_action (s q sh) : (actionF s q sh).original = actionTest s q (sh.map located) := by
  simp only [actionF,actionTest,any_map,oldAll,oldAny,apply_ite,old_point,old_bi,old_member,old_undo,
    old_tile,old_fixed,old_vlit]

private theorem old_pair (s : List Z3) : (paired s).original = Search.sentence s := by
  have oa (ts : List F) :
      allF ts (fun x => x.original) = allF (ts.map F.original) id := by
    induction ts with
    | nil => rfl
    | cons t ts ih => exact congrArg (Formula.conj t.original) ih
  simp only [paired,Search.sentence,branchF,Search.branch,oldAny,oldAll,oldBinds,oa,List.map_cons,
    List.map_nil,id_eq,old_cover,old_pack,old_lattice,old_action,allShifts_values,oldAll,old_conj,old_fixed,
    rigidTest,frobenius,detTest,le,equal,number,literal,disj,both,pow_two]

theorem bounds (s : List Z3) : (sentence s).maxVar ≤ 596 ∧
    (sentence s).degree ≤ 3 ∧ (sentence s).depth ≤ 597 := by
  have h := sentence_bounds s
  rw [← old_pair] at h
  exact ⟨(paired s).vars.trans_le h.1,(paired s).deg.trans_le h.2.1,(paired s).depth.trans_le h.2.2⟩

theorem correct (s : List Z3) (v : ℕ → ℝ) :
    (sentence s).TrueAt v ↔ (Search.sentence s).TrueAt v := by
  simpa only [sentence,← old_pair s] using (paired s).truth v

/-- Recognition from the closed-expression template. Its writer has no
centroid normalization step. Raw integer fields are repeated as literals. -/
theorem recognition_of_symbolic_writer (decision : BoundedRealDecision)
    (writer : PolynomialWriter VoxelTape.records (fun s => FieldTape.treeTape (sentence s))) :
    PolynomialIsohedralRecognition := by
  have serial : PolynomialWriter (fun f : BoundedFormula => FieldTape.treeTape f.val)
      (fun f : BoundedFormula => formulaCode f.val) := by
    obtain ⟨m,C,k,h⟩ := FieldTape.formula_writer
    exact ⟨m,C,k,fun f => h f.val⟩
  have d₁ := binaryPolytime_precompose (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun f : BoundedFormula => formulaCode f.val) id _ serial decision
  have d₂ := binaryPolytime_precompose VoxelTape.records (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun s => ⟨sentence s,bounds s⟩) _ writer d₁
  obtain ⟨m,C,k,h⟩ := binaryPolytime_precompose voxelsCode VoxelTape.records id _ VoxelTape.records_writer d₂
  refine ⟨m,C,k,fun P s hs hc => ?_⟩
  obtain ⟨b,time,ans⟩ := h s
  exact ⟨b,time,ans.trans ((correct s _).trans (sentence_iff_isohedral P s hs hc))⟩

end IsohedralPolycube.SymbolicCompiler
