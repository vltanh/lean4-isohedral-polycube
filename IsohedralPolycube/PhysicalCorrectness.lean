module
public import IsohedralPolycube.GroupRecognition
public import IsohedralPolycube.MemberAgreement
@[expose] public section
namespace IsohedralPolycube.PhysicalCorrectness
open PhysicalSource PhysicalTerms PhysicalSentence TemplateSyntax PositionValues SourceValues GridValues
open SyntaxAgreement MemberAgreement Search

theorem point_tree {A} (n : ℕ) (p : FormP A) (w : List A) :
    (FormP.point n p).tree w=allPoint n (p.tree w) := by
  change Formula.neg ((FormP.binds _ p.neg).tree w)=_
  rw [binds_tree]; rfl

theorem grid_good {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    {t} (ht : t∈grid r w) : t.map (r ∘ forget)=cells s := by
  simpa only [List.map_map] using (congrArg (List.map r) (grid_base r ht)).trans good

theorem grid_any {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    (p : FormP (Triple A)) (q : Z3 → Formula)
    (h : ∀ t ∈ grid r w, F (p.tree t) (q (gridValue r t))) :
    F ((gridFold r false p).tree w) (anyF (shifts (200000*s.length)) q) :=
  F.any_list (grid_values r good) h

theorem grid_all {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    (p : FormP (Triple A)) (q : Z3 → Formula)
    (h : ∀ t ∈ grid r w, F (p.tree t) (q (gridValue r t))) :
    F ((gridFold r true p).tree w) (allF (shifts (200000*s.length)) q) :=
  F.all_list (grid_values r good) h

theorem cover_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) (q : ℕ) :
    F ((cover r q).tree w) (coverTest s q (shifts (200000*s.length))) := by
  rw [cover,point_tree,coverTest]
  apply F.point
  apply (F.refl _).imp
  rw [anyFixed_tree]
  apply F.any
  intro i _
  apply grid_any r good
  intro t ht
  exact tile_ok _ (grid_good r good ht) i false (shifts_ok r t) (vec_ok _ _)

theorem pack_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) (q : ℕ) :
    F ((pack r q).tree w) (packTest s q (shifts (200000*s.length))) := by
  simp only [pack,packTest,allFixed_tree]
  apply F.all
  intro i _
  apply F.all
  intro j _
  apply grid_all r good
  intro t ht
  have disjoint :
      F ((FormP.point (pointStart q)
        (((tile (r ∘ forget) i (vec zeroV) true (vec (testPoint q))).and
          (tile (r ∘ forget) j (shiftsP r) true (vec (testPoint q)))).neg)).tree t)
        (allPoint (pointStart q) (.neg (both (tileAt s i 0 true (testPoint q))
          (tileAt s j (gridValue r t) true (testPoint q))))) := by
    rw [point_tree]
    apply F.point
    exact ((tile_ok _ (grid_good r good ht) i true (k:=0) (vec_ok zeroV _) (vec_ok _ _)).and
      (tile_ok _ (grid_good r good ht) j true (shifts_ok r t) (vec_ok _ _))).neg
  by_cases e : i=j
  · by_cases h : gridValue r t=0
    · simp only [e,h,true_and,↓reduceIte,FormP.choose,(zero_iff r good ht).2 h]
      exact F.refl _
    · have z : (allZero r).apply t=false := Bool.eq_false_iff.mpr (fun a => h ((zero_iff r good ht).1 a))
      simpa only [e, h, true_and, ↓reduceIte, FormP.choose, z, Bool.false_eq_true, ite_false]
        using disjoint
  · simpa only [e,false_and,↓reduceIte] using disjoint

theorem lattice_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) (q : ℕ) :
    F ((lattice r q).tree w) (latticeTest q (shifts (200000*s.length))) := by
  simp only [lattice,latticeTest,allFixed_tree]
  apply F.all
  intro i _
  apply F.all
  intro k _
  apply grid_any r good
  intro t _
  exact eqVec_ok (vec_ok _ _) (act_ok (mat_ok _ _) (shifts_ok r t))

theorem action_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) (q : ℕ) :
    F ((action r q).tree w) (actionTest s q (shifts (200000*s.length))) := by
  simp only [action,actionTest,allFixed_tree,anyFixed_tree]
  apply F.all
  intro i _
  apply F.any
  intro π _
  apply F.all
  intro j _
  by_cases h : π[j]?.getD 0 < q
  · simp only [h,↓reduceIte]
    apply grid_any r good
    intro t ht
    rw [point_tree]
    apply F.point
    exact (member_ok _ (grid_good r good ht) false (undo_ok j (undo_ok i (vec_ok _ _)))).iff
      (tile_ok _ (grid_good r good ht) _ false (shifts_ok r t) (vec_ok _ _))
  · simp only [h,↓reduceIte]; exact F.refl _

theorem branch_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) (q : ℕ) :
    F ((PhysicalSentence.branch r q).tree w) (Search.branch s q) := by
  let n := count r
  have nc : (n.tree w).maxVar=0 ∧ (n.tree w).degree=0 := tally_closed _ _
  let bc := fun (k : ℚ) => (TermP.fixed (.const k)).mul n
  have coef (k : ℚ) : T ((bc k).tree w) (.const (k*s.length)) :=
    ⟨fun v => by simp [bc,n,TermP.mul,TermP.fixed,Term.val,voxel_count r good],
      by simp [bc,TermP.mul,TermP.fixed,Term.maxVar,nc],
      by simp [bc,TermP.mul,TermP.fixed,Term.degree,nc]⟩
  have square (k : ℚ) :
      T (((bc k).mul (bc k)).tree w) (.const ((k*s.length)*(k*s.length))) :=
    ⟨fun v => by simp [TermP.mul,Term.val,(coef k).value],by simp [TermP.mul,Term.maxVar,(coef k).vars],
      by simp [TermP.mul,Term.degree,(coef k).degree]⟩
  have minus : T (((TermP.fixed (.const (-1))).mul (bc q)).tree w) (.const (-((q:ℚ)*s.length))) :=
    ⟨fun v => by simp [TermP.mul,TermP.fixed,Term.val,(coef q).value],
      by simp [TermP.mul,TermP.fixed,Term.maxVar,(coef q).vars],
      by simp [TermP.mul,TermP.fixed,Term.degree,(coef q).degree]⟩
  have frob := ((T.refl (sum3 fun i => dot (basisVars i) (basisVars i))).le (square 1000)).and
    (F.refl (Search.frobenius inverseVars 10))
  have det := ((T.refl (det3 basisVars)).eq (coef q)).or ((T.refl (det3 basisVars)).eq minus)
  have rig (i : ℕ) := (F.refl (eqId (tr (rotVars i)) (rotVars i))).and
    ((T.refl (dot (offsetVars i) (offsetVars i))).le (square 2000))
  unfold PhysicalSentence.branch Search.branch
  rw [binds_tree]
  apply F.bind
  rw [allFixed_tree]
  apply (F.refl _).and
  apply frob.and
  apply det.and
  apply (F.refl _).and
  apply F.and
  · simp only [id_eq, allFixed_tree]
    apply F.all
    intro i _
    simp only [rigidTest, both, pow_two]
    exact rig i
  · exact (cover_ok r good q).and ((pack_ok r good q).and ((lattice_ok r good q).and
      ((action_ok r good q).and (F.refl _))))

theorem agreement (s : List Z3) : F (PhysicalSentence.sentence s) (Search.sentence s) := by
  unfold PhysicalSentence.sentence template Search.sentence
  rw [anyFixed_tree]
  exact F.any _ (fun j _ => branch_ok id (by simp) (j+1))

theorem bounds (s : List Z3) : (PhysicalSentence.sentence s).maxVar ≤ 596 ∧
    (PhysicalSentence.sentence s).degree ≤ 3 ∧ (PhysicalSentence.sentence s).depth ≤ 597 := by
  have h := sentence_bounds s
  exact ⟨(agreement s).vars.trans_le h.1,(agreement s).degree.trans_le h.2.1,
    (agreement s).depth.trans_le h.2.2⟩

theorem correct (s : List Z3) (v : ℕ → ℝ) :
    (PhysicalSentence.sentence s).TrueAt v ↔ (Search.sentence s).TrueAt v := (agreement s).truth v

/-- Compose the voxel writer with a decision procedure for bounded real formulas. -/
theorem recognition_of_bounded_real_decision (decision : BoundedRealDecision) :
    PolynomialIsohedralRecognition := by
  obtain ⟨m,C,k,h⟩ := binaryPolytime_precompose voxelsCode (fun f : BoundedFormula => formulaCode f.val)
    (fun s => ⟨PhysicalSentence.sentence s,bounds s⟩) _ PhysicalSentence.sentence_writer decision
  refine ⟨m,C,k,fun P s hs hc => ?_⟩
  obtain ⟨b,time,ans⟩ := h s
  exact ⟨b,time,ans.trans ((correct s _).trans (sentence_iff_isohedral P s hs hc))⟩

end IsohedralPolycube.PhysicalCorrectness

namespace IsohedralPolycube

/-- The input parser and syntax encoder are native binary one-tape machines.
The middle pass supplies the formula events computed from the parsed records. -/
theorem polynomialRecognition_of_record_tree_writer_and_decision (decision : BoundedRealDecision)
    (middle : PolynomialWriter VoxelTape.records (fun s => FieldTape.treeTape (Search.sentence s))) :
    PolynomialIsohedralRecognition :=
  polynomialRecognition_of_extraction frameExtraction decision
    (VoxelTape.compilerBound_of_record_tree_writer middle)

end IsohedralPolycube

namespace IsohedralPolycube.SymbolicCompiler

/-- Recognition from the closed-expression template using the supplied writer
for voxel records. -/
theorem recognition_of_symbolic_writer (decision : BoundedRealDecision)
    (writer : PolynomialWriter VoxelTape.records (fun s => FieldTape.treeTape (sentence s))) :
    PolynomialIsohedralRecognition := by
  have serial : PolynomialWriter (fun f : BoundedFormula => FieldTape.treeTape f.val)
      (fun f : BoundedFormula => formulaCode f.val) := by
    obtain ⟨m, C, k, h⟩ := FieldTape.formula_writer
    exact ⟨m, C, k, fun f => h f.val⟩
  have d₁ := binaryPolytime_precompose (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun f : BoundedFormula => formulaCode f.val) id _ serial decision
  have d₂ := binaryPolytime_precompose VoxelTape.records
    (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun s => ⟨sentence s, bounds s⟩) _ writer d₁
  obtain ⟨m, C, k, h⟩ :=
    binaryPolytime_precompose voxelsCode VoxelTape.records id _ VoxelTape.records_writer d₂
  refine ⟨m, C, k, fun P s hs hc => ?_⟩
  obtain ⟨b, time, ans⟩ := h s
  exact ⟨b, time, ans.trans ((correct s _).trans (sentence_iff_isohedral P s hs hc))⟩

end IsohedralPolycube.SymbolicCompiler
