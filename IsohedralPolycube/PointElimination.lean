module

public import IsohedralPolycube.AffineProjection
public import IsohedralPolycube.GroupRecognition

@[expose] public section

/-! Separate lattice and placement parameters from spatial coordinates in the
actual recognition sentence. All products in the spatial tests have a left
factor independent of the spatial point. -/
namespace IsohedralPolycube.Search.Projection

def parameter (d : ℕ) : Term → Prop
  | .const _ => True
  | .var j => j < d
  | .add a b | .mul a b => parameter d a ∧ parameter d b

def affine (d : ℕ) : Term → Prop
  | .const _ | .var _ => True
  | .add a b => affine d a ∧ affine d b
  | .mul a b => parameter d a ∧ affine d b

def projectable (d : ℕ) : Formula → Prop
  | .bot => True
  | .le a b | .eq a b => affine d a ∧ affine d b
  | .neg f => projectable d f
  | .conj f g | .disj f g => projectable d f ∧ projectable d g
  | .ex j f => d ≤ j ∧ projectable d f

/-- Extend a frame assignment by the coordinates of a spatial point. -/
def pointEnvironment (d : ℕ) (p v : ℕ → ℝ) (j : ℕ) := if j < d then p j else v (j-d)

private theorem parameter_val (h : parameter d a) (p v : ℕ → ℝ) :
    a.val (pointEnvironment d p v) = a.val p := by
  induction a with
  | const c => rfl
  | var j => exact if_pos h
  | add a b ha hb => exact congrArg₂ (·+·) (ha h.1) (hb h.2)
  | mul a b ha hb => exact congrArg₂ (·*·) (ha h.1) (hb h.2)

def readTerm (d : ℕ) : Term → Aff
  | .const c => .param (.const c)
  | .var j => if j < d then .param (.var j) else .coord (j-d)
  | .add a b => .add (readTerm d a) (readTerm d b)
  | .mul a b => .scale a (readTerm d b)

private theorem readTerm_correct (h : affine d a) (p v : ℕ → ℝ) :
    (readTerm d a).value p v = a.val (pointEnvironment d p v) := by
  induction a with
  | const c => rfl
  | var j => by_cases e : j < d <;> simp [readTerm, Aff.value, pointEnvironment, Term.val,e]
  | add a b ha hb => exact congrArg₂ (·+·) (ha h.1) (hb h.2)
  | mul a b _ hb => exact congrArg₂ (·*·) (parameter_val h.1 p v).symm (hb h.2)

def weak (a b : Aff) : Matrix := .le (.add a (.scale (.const (-1)) b))

private theorem weak_iff (a b : Aff) (p v : ℕ → ℝ) :
    (weak a b).Holds p v ↔ a.value p v ≤ b.value p v := by
  simp [weak,Matrix.Holds,Aff.value,Term.val,← sub_eq_add_neg,sub_nonpos]

def readFormula (d : ℕ) : Formula → Matrix
  | .bot => .bot
  | .le a b => weak (readTerm d a) (readTerm d b)
  | .eq a b => .conj (weak (readTerm d a) (readTerm d b)) (weak (readTerm d b) (readTerm d a))
  | .neg f => .neg (readFormula d f)
  | .conj f g => .conj (readFormula d f) (readFormula d g)
  | .disj f g => .disj (readFormula d f) (readFormula d g)
  | .ex j f => (readFormula d f).elim (j-d)

private theorem update_join (p v : ℕ → ℝ) (hj : d ≤ j) (r : ℝ) :
    pointEnvironment d p (Function.update v (j-d) r) = Function.update (pointEnvironment d p v) j r := by
  funext k
  by_cases h : k=j
  · subst k; simp [pointEnvironment,not_lt.mpr hj]
  · by_cases hk : k < d
    · simp [pointEnvironment,h,hk,Function.update_of_ne]
    · have ne : k-d ≠ j-d := by omega
      simp [pointEnvironment,h,hk,ne,Function.update_of_ne]

theorem readFormula_correct (h : projectable d f) (p v : ℕ → ℝ) :
    (readFormula d f).Holds p v ↔ f.TrueAt (pointEnvironment d p v) := by
  induction f generalizing v with
  | bot => rfl
  | eq a b =>
    simp only [readFormula,Matrix.Holds,weak_iff,readTerm_correct h.1,readTerm_correct h.2,
      Formula.TrueAt]
    exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩
  | le a b => simpa only [readFormula,weak_iff,readTerm_correct h.1,readTerm_correct h.2,Formula.TrueAt]
  | neg f ih => exact not_congr (ih h v)
  | conj f g hf hg => exact and_congr (hf h.1 v) (hg h.2 v)
  | disj f g hf hg => exact or_congr (hf h.1 v) (hg h.2 v)
  | ex j f ih =>
    change ((readFormula d f).elim (j-d)).Holds p v ↔ ∃ r : ℝ, _
    rw [Matrix.elim_correct]
    exact exists_congr (fun r => (ih h.2 _).trans (by rw [update_join _ _ h.1]))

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

private theorem Aff.emit_val (a : Aff) (p : ℕ → ℝ) :
    a.emit.val p = a.value p (fun _ => 0) := by
  induction a <;> simp_all [emit,Term.val,value]

private theorem Matrix.emit_correct (f : Matrix) (p : ℕ → ℝ) :
    f.emit.TrueAt p ↔ f.Holds p (fun _ => 0) := by
  induction f <;> simp_all [emit,Formula.TrueAt,Holds,Aff.emit_val,Term.val]

theorem Matrix.emit_depth (f : Matrix) : f.emit.depth = 0 := by
  induction f <;> simp_all [emit,Formula.depth]

private theorem all_projectable (xs : List α) (F : α → Formula)
    (h : ∀ x ∈ xs, projectable d (F x)) : projectable d (allF xs F) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

private theorem any_projectable (xs : List α) (F : α → Formula)
    (h : ∀ x ∈ xs, projectable d (F x)) : projectable d (anyF xs F) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

private theorem point_projectable {d : ℕ} {f : Formula} (h : projectable d f) :
    projectable d (allPoint d f) := by
  change (d ≤ d ∧ d ≤ d+1 ∧ d ≤ d+2 ∧ projectable d f)
  exact ⟨by omega,by omega,by omega,h⟩

/-- Parameter-only matrices may act on vectors affine in the point. -/
private theorem affine_act {A : Mat} {x : Vec}
    (hA : ∀ i j, parameter d (A i j)) (hx : ∀ i, affine d (x i)) :
    ∀ i, affine d (act A x i) := fun i =>
  ⟨⟨hA i 0,hx 0⟩,⟨hA i 1,hx 1⟩,⟨hA i 2,hx 2⟩⟩

private theorem affine_sub {x y : Vec}
    (hx : ∀ i, affine d (x i)) (hy : ∀ i, affine d (y i)) :
    ∀ i, affine d (subV x y i) := fun i => ⟨hx i,trivial,hy i⟩

private theorem paramMat (k d : ℕ) (h : k+8 < d) (i j : Axis) :
    parameter d (matAt k i j) := by
  have hi := i.isLt; have hj := j.isLt
  change k+3*i.val+j.val < d
  change i.val < 3 at hi; change j.val < 3 at hj
  omega

private theorem basisParam {q : ℕ} (i j : Axis) : parameter (pointStart q) (basisVars i j) :=
  paramMat _ _ (by unfold pointStart; omega) i j

private theorem inverseParam {q : ℕ} (i j : Axis) : parameter (pointStart q) (inverseVars i j) :=
  paramMat _ _ (by unfold pointStart; omega) i j

private theorem rotationParam {i q : ℕ} (hi : i < q) (j k : Axis) :
    parameter (pointStart q) (rotVars i j k) :=
  paramMat _ _ (by unfold pointStart; omega) j k

private theorem offsetParam {i q : ℕ} (hi : i < q) (k : Axis) :
    parameter (pointStart q) (offsetVars i k) := by
  have hk := k.isLt
  change k.val < 3 at hk
  change 27+12*i+k.val < 18+12*q
  omega

private theorem affine_unplace {x : Vec} {i q : ℕ} (hi : i < q)
    (hx : ∀ j, affine (pointStart q) (x j)) : ∀ j, affine (pointStart q) (unplace i x j) :=
  affine_act (fun j k => rotationParam hi k j) (affine_sub hx (fun _ => trivial))

private theorem member_good (s : List Z3) (o : Bool) (x : Vec) (hx : ∀ j, affine d (x j)) :
    projectable d (member s o x) := by
  apply any_projectable
  intro z _
  apply all_projectable
  intro j _
  cases o <;> simp [both,ltF,affine,projectable,hx]

private theorem tile_good (s : List Z3) {i q : ℕ} (hi : i < q) (z : Z3) (o : Bool) :
    projectable (pointStart q) (tileAt s i z o (testPoint q)) :=
  member_good _ _ _ (affine_unplace hi (affine_sub (fun _ => trivial)
    (affine_act basisParam (fun _ => trivial))))

private theorem cell_good (q : ℕ) : projectable (pointStart q) (cellTest (testPoint q)) := by
  apply all_projectable
  intro k _
  have hx : affine (pointStart q) (act inverseVars (testPoint q) k) :=
    affine_act (A := inverseVars) (x := testPoint q) inverseParam (fun _ => trivial) k
  exact ⟨⟨trivial,hx⟩,trivial,hx⟩

private theorem cover_good (s : List Z3) (q : ℕ) (zs : List Z3) :
    projectable (pointStart q) (coverTest s q zs) :=
  point_projectable ⟨cell_good q,any_projectable _ _ (fun i hi =>
    any_projectable _ _ (fun z _ => tile_good s (List.mem_range.mp hi) z false))⟩

private theorem pack_good (s : List Z3) (q : ℕ) (zs : List Z3) :
    projectable (pointStart q) (packTest s q zs) := by
  apply all_projectable
  intro i hi
  apply all_projectable
  intro j hj
  apply all_projectable
  intro z _
  split
  · trivial
  · exact point_projectable ⟨tile_good s (List.mem_range.mp hi) _ true,
      tile_good s (List.mem_range.mp hj) _ true⟩

private theorem action_good (s : List Z3) (q : ℕ) (zs : List Z3) :
    projectable (pointStart q) (actionTest s q zs) := by
  apply all_projectable
  intro i hi
  apply any_projectable
  intro π _
  apply all_projectable
  intro j hj
  dsimp only
  split
  · rename_i hk
    apply any_projectable
    intro z _
    have left := member_good s false _ (affine_unplace (List.mem_range.mp hj)
      (affine_unplace (List.mem_range.mp hi) (x := testPoint q) (fun _ => trivial)))
    have right := tile_good s hk z false
    exact point_projectable ⟨⟨left,right⟩,right,left⟩
  · trivial

private theorem eqId_good {A B : Mat} (hA : ∀ i j, parameter d (A i j))
    (hB : ∀ i j, affine d (B i j)) : projectable d (eqId A B) :=
  all_projectable _ _ (fun i _ => all_projectable _ _ (fun j _ =>
    ⟨affine_act hA (fun k => hB k j) i,trivial⟩))

private theorem frob_good {A : Mat} (hA : ∀ i j, parameter d (A i j))
    (hv : ∀ i j, affine d (A i j)) (r : ℚ) : projectable d (frobenius A r) :=
  ⟨⟨affine_act hA (hv 0) 0,affine_act hA (hv 1) 1,affine_act hA (hv 2) 2⟩,trivial⟩

private theorem det_good (q : ℕ) (r : ℚ) : projectable (pointStart q) (detTest r) := by
  simp [detTest,det3,sub,projectable,affine,parameter,basisVars,matAt,pointStart] <;> omega

private theorem base_good (q : ℕ) : projectable (pointStart q) baseTest :=
  ⟨all_projectable _ _ (fun _ _ => ⟨trivial,trivial⟩),
    all_projectable _ _ (fun _ _ => all_projectable _ _ (fun _ _ => ⟨trivial,trivial⟩))⟩

private theorem rigid_good {i q : ℕ} (hi : i < q) (n : ℕ) :
    projectable (pointStart q) (rigidTest n i) :=
  ⟨eqId_good (fun j k => rotationParam hi k j) (fun _ _ => trivial),
    ⟨⟨⟨offsetParam hi 0,trivial⟩,⟨offsetParam hi 1,trivial⟩,⟨offsetParam hi 2,trivial⟩⟩,trivial⟩⟩

private theorem lattice_good (q : ℕ) (zs : List Z3) : projectable (pointStart q) (latticeTest q zs) :=
  all_projectable _ _ (fun i hi => all_projectable _ _ (fun k _ => any_projectable _ _ (fun z _ =>
    all_projectable _ _ (fun axis _ => ⟨affine_act (rotationParam (List.mem_range.mp hi))
      (x := tr basisVars k) (fun _ => trivial) axis,
      affine_act basisParam (x := integerV z) (fun _ => trivial) axis⟩))))

def tests (s : List Z3) (q : ℕ) : List Formula :=
  let n := s.length
  let sh := shifts (200000*n)
  [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), coverTest s q sh,
    packTest s q sh, latticeTest q sh, actionTest s q sh]

private theorem tests_good (s : List Z3) (q : ℕ) : projectable (pointStart q) (allF (tests s q) id) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ True
  exact ⟨eqId_good inverseParam (fun _ _ => trivial),
    ⟨frob_good basisParam (fun _ _ => trivial) _,frob_good inverseParam (fun _ _ => trivial) _⟩,
    det_good q _,base_good q,all_projectable _ _ (fun i hi => rigid_good (List.mem_range.mp hi) _),
    cover_good _ _ _,pack_good _ _ _,lattice_good _ _,action_good _ _ _,trivial⟩

def frameMatrix (s : List Z3) (q : ℕ) : Formula :=
  (readFormula (pointStart q) (allF (tests s q) id)).emit

def frameBranch (s : List Z3) (q : ℕ) : Formula :=
  (List.range (pointStart q)).foldr Formula.ex (frameMatrix s q)

def existentialSentence (s : List Z3) := anyF (List.range 48) fun j => frameBranch s (j+1)

theorem frameMatrix_quantifier_free (s : List Z3) (q : ℕ) : (frameMatrix s q).depth = 0 :=
  Matrix.emit_depth _

private theorem bind_prefix (xs : List ℕ) (hxs : ∀ j ∈ xs, j < d)
    (f g : Formula) (h : ∀ v : ℕ → ℝ, (∀ k, d ≤ k → v k = 0) → (f.TrueAt v ↔ g.TrueAt v))
    (v : ℕ → ℝ) (hv : ∀ k, d ≤ k → v k = 0) :
    (xs.foldr Formula.ex f).TrueAt v ↔ (xs.foldr Formula.ex g).TrueAt v := by
  induction xs generalizing v with
  | nil => exact h v hv
  | cons i xs ih =>
    apply exists_congr
    intro r
    exact ih (fun k hk => hxs k (by simp [hk])) _ (fun k hk => by
      have ne : k ≠ i := by have := hxs i (by simp); omega
      rw [Function.update_of_ne ne]; exact hv k hk)

theorem frameBranch_correct (s : List Z3) (q : ℕ) :
    (frameBranch s q).TrueAt (fun _ => 0) ↔ (branch s q).TrueAt (fun _ => 0) := by
  apply bind_prefix _ (fun _ hi => List.mem_range.mp hi) _ (allF (tests s q) id) _ _ (fun _ _ => rfl)
  intro v hv
  have eqv : pointEnvironment (pointStart q) v (fun _ => 0) = v := by
    funext k; by_cases hk : k < pointStart q
    · simp [pointEnvironment,hk]
    · simp [pointEnvironment,hk,hv k (by omega)]
  exact (Matrix.emit_correct _ v).trans ((readFormula_correct (tests_good s q) v _).trans (by rw [eqv]))

/-- The only quantified reals are the frame coordinates. There are at most
594 in a branch, including rotations, offsets, a basis and its inverse. -/
theorem existentialSentence_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (existentialSentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  apply Iff.trans _ (sentence_iff_isohedral P s hs hc)
  simp only [existentialSentence,sentence,anyF_spec,frameBranch_correct]

theorem frame_variable_bound (j : ℕ) (hj : j ∈ List.range 48) : pointStart (j+1) ≤ 594 := by
  have := List.mem_range.mp hj
  unfold pointStart
  omega

end IsohedralPolycube.Search.Projection
