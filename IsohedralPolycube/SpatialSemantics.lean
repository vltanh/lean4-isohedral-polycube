module

public import IsohedralPolycube.Recognition

@[expose] public section

/-! Exact interpretation of the three point-quantified tests, including the
position of the integer-shift quantifier in the whole-tile action test. -/
noncomputable section

namespace IsohedralPolycube.Search

/-- Evaluate the entries of a symbolic matrix at a real assignment. -/
def coefficients (v : ℕ → ℝ) (a : Mat) : Matrix Axis Axis ℝ :=
  fun i j => (a i j).val v

/-- Apply a real three-by-three matrix to a Euclidean vector by its three row sums. -/
def matPoint (a : Axis → Axis → ℝ) (x : V) : V := WithLp.toLp 2 fun i =>
  a i 0 * x 0 + (a i 1 * x 1 + a i 2 * x 2)

/-- Invert the affine placement using the transposed stored rotation and stored translation. -/
def inversePlacement (v : ℕ → ℝ) (i : ℕ) (x : V) : V :=
  matPoint (coefficients v (tr (rotVars i))) (x - numericPoint v (offsetVars i))

/-- The coefficient blocks represent the supplied frame precisely when their
basis, inverse basis and inverse rigid placements agree on every vector. This
condition is independent of all voxel sets, tiling predicates and search tests. -/
structure FrameCoordinates {q : ℕ} (F : Frame q) (v : ℕ → ℝ) : Prop where
  basis : ∀ x : V, matPoint (coefficients v basisVars) x = F.basis x
  inverse : ∀ x : V, matPoint (coefficients v inverseVars) x = F.basis.symm x
  placements : ∀ (i : Fin q) (x : V), inversePlacement v i.val x = (F.move i).symm x

private def pointAssignment (v : ℕ → ℝ) (d : ℕ) (x : V) : ℕ → ℝ :=
  Function.update (Function.update (Function.update v d (x 0)) (d+1) (x 1)) (d+2) (x 2)

private theorem assignment_below (v : ℕ → ℝ) (d : ℕ) (x : V) (i : ℕ) (hi : i < d) :
    pointAssignment v d x i = v i := by
  simp [pointAssignment, Function.update_of_ne (show i ≠ d+2 by omega),
    Function.update_of_ne (show i ≠ d+1 by omega), Function.update_of_ne (show i ≠ d by omega)]

private theorem allPoint_iff (v : ℕ → ℝ) (d : ℕ) (f : Formula) :
    (allPoint d f).TrueAt v ↔ ∀ x : V, f.TrueAt (pointAssignment v d x) := by
  classical
  change (¬ ∃ a b c : ℝ, ¬ f.TrueAt (Function.update
    (Function.update (Function.update v d a) (d+1) b) (d+2) c)) ↔ _
  constructor
  · intro h x
    by_contra hn
    exact h ⟨x 0, x 1, x 2, hn⟩
  · rintro h ⟨a, b, c, hn⟩
    exact hn (h (WithLp.toLp 2 (![a,b,c] : Axis → ℝ)))

private theorem point_at (v : ℕ → ℝ) (q : ℕ) (x : V) :
    numericPoint (pointAssignment v (pointStart q) x) (testPoint q) = x := by
  ext k
  fin_cases k <;> simp [numericPoint, testPoint, vecAt, Term.val, pointAssignment,
    Function.update, pointStart, Nat.add_assoc]

private theorem matrix_at (v : ℕ → ℝ) (d k : ℕ) (x : V) (hk : k+8 < d) :
    coefficients (pointAssignment v d x) (matAt k) = coefficients v (matAt k) := by
  funext i j
  change pointAssignment v d x (k+3*i.val+j.val) = _
  apply assignment_below
  have hi := i.isLt
  have hj := j.isLt
  change i.val < 3 at hi
  change j.val < 3 at hj
  omega

private theorem vector_at (v : ℕ → ℝ) (d k : ℕ) (x : V) (hk : k+2 < d) :
    numericPoint (pointAssignment v d x) (vecAt k) = numericPoint v (vecAt k) := by
  ext j
  change pointAssignment v d x (k+j.val) = _
  apply assignment_below
  have hj := j.isLt
  change j.val < 3 at hj
  omega

private theorem numeric_sub (v : ℕ → ℝ) (a b : Vec) :
    numericPoint v (subV a b) = numericPoint v a - numericPoint v b := by
  ext i
  change (a i).val v + (-1 : ℚ) * (b i).val v = (a i).val v - (b i).val v
  norm_num
  <;> ring

private theorem numeric_act (v : ℕ → ℝ) (a : Mat) (x : Vec) :
    numericPoint v (act a x) = matPoint (coefficients v a) (numericPoint v x) := rfl

private theorem numeric_integer (v : ℕ → ℝ) (z : Z3) :
    numericPoint v (integerV z) = zvec z := by
  ext i
  change (((z i : ℤ) : ℚ) : ℝ) = (z i : ℝ)
  norm_num

private theorem representation_at {q : ℕ} {F : Frame q} {v : ℕ → ℝ}
    (C : FrameCoordinates F v) (x : V) :
    FrameCoordinates F (pointAssignment v (pointStart q) x) := by
  constructor
  · intro t
    rw [show coefficients (pointAssignment v (pointStart q) x) basisVars =
      coefficients v basisVars from matrix_at v _ 0 x (by unfold pointStart; omega)]
    exact C.basis t
  · intro t
    rw [show coefficients (pointAssignment v (pointStart q) x) inverseVars =
      coefficients v inverseVars from matrix_at v _ 9 x (by unfold pointStart; omega)]
    exact C.inverse t
  · intro i t
    have hi := i.isLt
    have hm := matrix_at v (pointStart q) (18+12*i.val) x (by unfold pointStart; omega)
    have ht := vector_at v (pointStart q) (27+12*i.val) x (by unfold pointStart; omega)
    have hm' : coefficients (pointAssignment v (pointStart q) x) (tr (rotVars i.val)) =
        coefficients v (tr (rotVars i.val)) :=
      congrArg (fun a : Axis → Axis → ℝ => fun j k => a k j) hm
    unfold inversePlacement
    rw [hm', show numericPoint (pointAssignment v (pointStart q) x) (offsetVars i.val) = _ from ht]
    exact C.placements i t

private theorem unplace_numeric {q : ℕ} {F : Frame q} {v : ℕ → ℝ}
    (C : FrameCoordinates F v) (i : Fin q) (x : Vec) :
    numericPoint v (unplace i.val x) = (F.move i).symm (numericPoint v x) := by
  unfold unplace
  rw [numeric_act, numeric_sub]
  exact C.placements i _

private theorem cell_spec {q : ℕ} {F : Frame q} {v : ℕ → ℝ} (C : FrameCoordinates F v)
    (y : Vec) : (cellTest y).TrueAt v ↔ numericPoint v y ∈ F.cell := by
  unfold cellTest
  rw [allF_spec]
  have a (j : Axis) : j ∈ axes := by fin_cases j <;> simp [axes]
  have e (j : Axis) : (act inverseVars y j).val v = (F.basis.symm (numericPoint v y)) j :=
    congrArg (fun t : V => t j) ((numeric_act v inverseVars y).trans (C.inverse _))
  constructor
  · intro h j
    have hj := h j (a j)
    simpa [both, ltF, Formula.TrueAt, Term.val, e] using hj
  · intro h j _
    simpa [both, ltF, Formula.TrueAt, Term.val, e] using h j

/-- The closed or strict voxel set represented by the corresponding membership test. -/
private def voxelSet (s : Finset Z3) (o : Bool) : Set V :=
  if o then openVoxels s else shape s

private theorem tile_spec {q : ℕ} {F : Frame q} {v : ℕ → ℝ} (C : FrameCoordinates F v)
    (s : List Z3) (hs : s.Nodup) (i : Fin q) (z : Z3) (o : Bool) (y : Vec) :
    (tileAt s i.val z o y).TrueAt v ↔ numericPoint v y ∈ F.tile (voxelSet s.toFinset o) (i,z) := by
  let t := unplace i.val (subV y (act basisVars (integerV z)))
  have he : numericPoint v t = (F.move i).symm (numericPoint v y - F.shift z) := by
    dsimp only [t]
    rw [unplace_numeric C, numeric_sub, numeric_act, numeric_integer, C.basis]
    <;> rfl
  have hm : (member s o t).TrueAt v ↔ numericPoint v t ∈ voxelSet s.toFinset o := by
    cases o
    · exact member_closed s hs v t
    · exact member_open s hs v t
  change (member s o t).TrueAt v ↔ _
  rw [hm, he]
  constructor
  · intro h
    refine ⟨numericPoint v y - F.shift z, ⟨_, h, (F.move i).apply_symm_apply _⟩, ?_⟩
    change numericPoint v y - F.shift z + F.shift z = _
    abel
  · rintro ⟨_, ⟨p, hp, rfl⟩, heq⟩
    change F.move i p + F.shift z = numericPoint v y at heq
    rw [← heq, add_sub_cancel_right, (F.move i).symm_apply_apply]
    exact hp

private theorem cover_spec {q : ℕ} {F : Frame q} {v : ℕ → ℝ} (C : FrameCoordinates F v)
    (s : List Z3) (hs : s.Nodup) (sh : List Z3) :
    (coverTest s q sh).TrueAt v ↔ ∀ x ∈ F.cell, ∃ i : Fin q, ∃ z ∈ sh, x ∈ F.tile (shape s.toFinset) (i,z) := by
  classical
  unfold coverTest
  rw [allPoint_iff]
  constructor
  · intro h x hx
    have c := representation_at C x
    have hcell := (cell_spec c (testPoint q)).2 (by rwa [point_at])
    rcases h x with hn|hsome
    · exact False.elim (hn hcell)
    · obtain ⟨i, hi, hshift⟩ := (anyF_spec _ _ _).1 hsome
      obtain ⟨z, hz, ht⟩ := (anyF_spec _ _ _).1 hshift
      let ii : Fin q := ⟨i, List.mem_range.mp hi⟩
      refine ⟨ii, z, hz, ?_⟩
      simpa only [point_at, voxelSet, Bool.false_eq_true, if_false] using
        (tile_spec c s hs ii z false (testPoint q)).1 ht
  · intro h x
    have c := representation_at C x
    by_cases hx : x ∈ F.cell
    · obtain ⟨i,z,hz,ht⟩ := h x hx
      right
      apply (anyF_spec _ _ _).2
      refine ⟨i.val, List.mem_range.mpr i.isLt, (anyF_spec _ _ _).2 ⟨z,hz,?_⟩⟩
      apply (tile_spec c s hs i z false (testPoint q)).2
      rwa [point_at]
    · left
      intro hcell
      exact hx (by simpa only [point_at] using (cell_spec c (testPoint q)).1 hcell)

private def placed {q : ℕ} (F : Frame q) (i : Fin q) (z : Z3) : Rigid :=
  (F.move i).trans (slide (F.shift z))

private theorem placed_image {q : ℕ} (F : Frame q) (i : Fin q) (z : Z3) (P : Set V) :
    placed F i z '' P = F.tile P (i,z) := by
  change ((slide (F.shift z)) ∘ (F.move i)) '' P = _
  rw [Set.image_comp]
  <;> rfl

private theorem pack_spec {q : ℕ} {F : Frame q} {v : ℕ → ℝ} (C : FrameCoordinates F v)
    (s : List Z3) (hs : s.Nodup) (sh : List Z3) :
    (packTest s q sh).TrueAt v ↔ ∀ (i j : Fin q), ∀ z ∈ sh, (i ≠ j ∨ z ≠ 0) →
      Disjoint (interior (F.rep (shape s.toFinset) i)) (interior (F.tile (shape s.toFinset) (j,z))) := by
  classical
  have pointwise (i j : Fin q) (z : Z3) :
      (allPoint (pointStart q) (.neg (both (tileAt s i.val 0 true (testPoint q))
        (tileAt s j.val z true (testPoint q))))).TrueAt v ↔
        Disjoint (interior (F.rep (shape s.toFinset) i)) (interior (F.tile (shape s.toFinset) (j,z))) := by
    have raw := rigid_disjoint_openVoxels_iff s.toFinset s.toFinset (placed F i 0) (placed F j z)
    simp only [placed_image] at raw
    rw [allPoint_iff, ← show Disjoint (F.tile (openVoxels s.toFinset) (i,0)) (F.tile (openVoxels s.toFinset) (j,z)) ↔
        Disjoint (interior (F.rep (shape s.toFinset) i)) (interior (F.tile (shape s.toFinset) (j,z))) from
        (by simpa only [show F.tile (shape s.toFinset) (i,0) = F.rep (shape s.toFinset) i by simp [Frame.tile]] using raw)]
    rw [Set.disjoint_left]
    constructor
    · intro h x hx hy
      apply h x
      exact ⟨(tile_spec (representation_at C x) s hs i 0 true (testPoint q)).2 (by rwa [point_at]),
        (tile_spec (representation_at C x) s hs j z true (testPoint q)).2 (by rwa [point_at])⟩
    · intro h x hx
      exact h
        (by simpa only [point_at, voxelSet, Bool.true_eq, if_true] using
          (tile_spec (representation_at C x) s hs i 0 true (testPoint q)).1 hx.1)
        (by simpa only [point_at, voxelSet, Bool.true_eq, if_true] using
          (tile_spec (representation_at C x) s hs j z true (testPoint q)).1 hx.2)
  unfold packTest
  simp only [allF_spec]
  constructor
  · intro h i j z hz hne
    have hd : ¬ (i.val = j.val ∧ z = 0) := by
      rintro ⟨e,rfl⟩
      exact hne.elim (fun h => h (Fin.ext e)) (fun h => h rfl)
    exact (pointwise i j z).1 (by simpa [hd] using h i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt) z hz)
  · intro h i hi j hj z hz
    by_cases hd : i=j ∧ z=0
    · simp [hd, Formula.TrueAt]
    · let ii : Fin q := ⟨i,List.mem_range.mp hi⟩
      let jj : Fin q := ⟨j,List.mem_range.mp hj⟩
      have hne : ii ≠ jj ∨ z ≠ 0 := by
        by_contra! hn
        exact hd ⟨congrArg Fin.val hn.1, hn.2⟩
      simpa [hd] using (pointwise ii jj z).2 (h ii jj z hz hne)

/-- The two implemented point-quantified search clauses characterize the
indexed orbit of a represented frame, globally, under its radius bounds. -/
theorem spatialTests_iff_global {q : ℕ} (F : Frame q) (v : ℕ → ℝ)
    (coords : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup)
    (bounds : F.Bounds (shape s.toFinset) s.length) :
    ((coverTest s q (shifts (200000*s.length))).TrueAt v ∧
      (packTest s q (shifts (200000*s.length))).TrueAt v) ↔
      (∀ x, ∃ t, x ∈ F.tile (shape s.toFinset) t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile (shape s.toFinset) t))
        (interior (F.tile (shape s.toFinset) u))) :=
  (and_congr (cover_spec coords s hs _) (pack_spec coords s hs _)).trans
    (F.indexedChecks_iff_cover_pack _ _ bounds)

private theorem composed_membership {q : ℕ} {F : Frame q} {v : ℕ → ℝ}
    (C : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup) (i j : Fin q) (y : Vec) :
    (member s false (unplace j.val (unplace i.val y))).TrueAt v ↔
      numericPoint v y ∈ F.move i '' F.rep (shape s.toFinset) j := by
  rw [member_closed s hs, unplace_numeric C, unplace_numeric C]
  constructor
  · intro h
    exact ⟨_, ⟨_, h, (F.move j).apply_symm_apply _⟩, (F.move i).apply_symm_apply _⟩
  · rintro ⟨_, ⟨p,hp,rfl⟩, he⟩
    rw [← he, (F.move i).symm_apply_apply, (F.move j).symm_apply_apply]
    exact hp

private theorem equiv_pred (v : ℕ → ℝ) (a b : Formula) :
    (iffF a b).TrueAt v ↔ (a.TrueAt v ↔ b.TrueAt v) := by
  change ((¬ a.TrueAt v ∨ b.TrueAt v) ∧ (¬ b.TrueAt v ∨ a.TrueAt v)) ↔ _
  tauto

private theorem images_iff {q : ℕ} {F : Frame q} {v : ℕ → ℝ}
    (C : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup) (i j k : Fin q) (z : Z3) :
    (allPoint (pointStart q) (iffF (member s false (unplace j.val (unplace i.val (testPoint q))))
      (tileAt s k.val z false (testPoint q)))).TrueAt v ↔
      F.move i '' F.rep (shape s.toFinset) j = F.tile (shape s.toFinset) (k,z) := by
  rw [allPoint_iff, Set.ext_iff]
  apply forall_congr'
  intro x
  rw [equiv_pred, composed_membership (representation_at C x) s hs i j,
    tile_spec (representation_at C x) s hs k z false, point_at]
  <;> rfl

private theorem perm_list {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    List.ofFn (fun j => (σ j).val) ∈ (List.range q).permutations := by
  let p := List.ofFn (fun j => (σ j).val)
  have hd : p.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j h
    apply Fin.ext
    have hi : i.val < q := by simpa [p] using i.isLt
    have hj : j.val < q := by simpa [p] using j.isLt
    have h' : (σ ⟨i.val,hi⟩).val = (σ ⟨j.val,hj⟩).val := by
      simpa only [p, List.getElem_ofFn] using h
    have eq := σ.injective (Fin.ext h')
    exact congrArg (fun k : Fin q => k.val) eq
  apply List.mem_permutations.mpr
  apply (List.perm_ext_iff_of_nodup hd (List.nodup_range)).mpr
  intro n
  rw [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact (σ j).isLt
  · intro hn
    refine ⟨σ.symm ⟨n,hn⟩, ?_⟩
    simp

/-- Interpreting the implemented action clause gives one permutation for each
rigid representative and one shift for each entire image tile. Both choices
precede the universal point test. This holds for any proposed shift list. -/
theorem actionTest_iff_images {q : ℕ} (F : Frame q) (v : ℕ → ℝ)
    (coords : FrameCoordinates F v) (s : List Z3) (hs : s.Nodup) (sh : List Z3) :
    (actionTest s q sh).TrueAt v ↔
      ∀ i : Fin q, ∃ σ : Equiv.Perm (Fin q), ∀ j : Fin q, ∃ z ∈ sh,
        F.move i '' F.rep (shape s.toFinset) j = F.tile (shape s.toFinset) (σ j,z) := by
  classical
  unfold actionTest
  simp only [allF_spec, anyF_spec]
  constructor
  · intro h i
    obtain ⟨p,hp,hr⟩ := h i.val (List.mem_range.mpr i.isLt)
    have hperm := List.mem_permutations.mp hp
    have hlen : p.length = q := hperm.length_eq.trans List.length_range
    let f : Fin q → Fin q := fun j => ⟨p[j.val]?.getD 0, by
      have hlt : j.val < p.length := hlen.symm ▸ j.isLt
      rw [List.getElem?_eq_getElem hlt]
      exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hlt))⟩
    have onto : Function.Surjective f := by
      intro k
      have hmem := hperm.mem_iff.mpr (List.mem_range.mpr k.isLt)
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨j,hlen ▸ hj⟩, Fin.ext ?_⟩
      change p[j]?.getD 0 = k.val
      simpa only [List.getElem?_eq_getElem hj, Option.getD_some] using he
    let σ := Equiv.ofBijective f onto.bijective_of_finite
    refine ⟨σ, ?_⟩
    intro j
    have hj := hr j.val (List.mem_range.mpr j.isLt)
    have hk : p[j.val]?.getD 0 < q := (f j).isLt
    simp only [if_pos hk, anyF_spec] at hj
    obtain ⟨z,hz,ht⟩ := hj
    exact ⟨z,hz,(images_iff coords s hs i j (σ j) z).1 ht⟩
  · intro h i hi
    let ii : Fin q := ⟨i, List.mem_range.mp hi⟩
    obtain ⟨σ,hσ⟩ := h ii
    refine ⟨_, perm_list σ, ?_⟩
    intro j hj
    let jj : Fin q := ⟨j,List.mem_range.mp hj⟩
    have hj' : j < (List.ofFn (fun a => (σ a).val)).length := by
      rw [List.length_ofFn]
      exact List.mem_range.mp hj
    have he : (List.ofFn (fun a => (σ a).val))[j]?.getD 0 = (σ jj).val := by
      rw [List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_ofFn]
    obtain ⟨z,hz,ht⟩ := hσ jj
    simp only [he, if_pos (σ jj).isLt, anyF_spec]
    exact ⟨z,hz,(images_iff coords s hs ii jj (σ jj) z).2 ht⟩

/-- Formula clauses involving only the basis, representative isometries and
their normalisation of the lattice. No test of a spatial point occurs here. -/
def MatrixTests (s : List Z3) (q : ℕ) (v : ℕ → ℝ) : Prop :=
  (eqId inverseVars basisVars).TrueAt v ∧
  (both (frobenius basisVars (1000*(s.length : ℚ))) (frobenius inverseVars 10)).TrueAt v ∧
  (detTest ((q : ℚ)*(s.length : ℚ))).TrueAt v ∧ baseTest.TrueAt v ∧
  (allF (List.range q) (rigidTest s.length)).TrueAt v ∧
  (latticeTest q (shifts (200000*s.length))).TrueAt v

theorem exists_block (xs : List ℕ) (f : Formula) (v : ℕ → ℝ) :
    (xs.foldr Formula.ex f).TrueAt v ↔
      ∃ w : ℕ → ℝ, (∀ k ∉ xs, w k = v k) ∧ f.TrueAt w := by
  induction xs generalizing v with
  | nil =>
    constructor
    · intro h
      exact ⟨v,fun _ _ => rfl,h⟩
    · rintro ⟨w,hw,h⟩
      have e : w = v := funext fun k => hw k (by simp)
      rwa [← e]
  | cons i xs ih =>
    change (∃ r : ℝ, (xs.foldr Formula.ex f).TrueAt (Function.update v i r)) ↔ _
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨w,hw,hf⟩ := (ih _).1 hr
      refine ⟨w,?_,hf⟩
      intro k hk
      have hki : k ≠ i := fun e => hk (by simp [e])
      rw [hw k (fun h => hk (List.mem_cons_of_mem _ h)), Function.update_of_ne hki]
    · rintro ⟨w,hw,hf⟩
      refine ⟨w i,(ih _).2 ⟨w,?_,hf⟩⟩
      intro k hk
      by_cases hki : k=i
      · simp [hki]
      · rw [Function.update_of_ne hki]
        exact hw k (by simp [hk,hki])

theorem branch_parts (s : List Z3) (q : ℕ) (v : ℕ → ℝ) :
    (branch s q).TrueAt v ↔ ∃ w : ℕ → ℝ, (∀ k, pointStart q ≤ k → w k = v k) ∧
      MatrixTests s q w ∧ (coverTest s q (shifts (200000*s.length))).TrueAt w ∧
      (packTest s q (shifts (200000*s.length))).TrueAt w ∧
      (actionTest s q (shifts (200000*s.length))).TrueAt w := by
  unfold branch
  rw [exists_block]
  apply exists_congr
  intro w
  simp only [List.mem_range, Nat.not_lt, allF, List.foldr_cons, List.foldr_nil, id_eq,
    Formula.TrueAt, MatrixTests, both, Nat.cast_mul]
  tauto

end IsohedralPolycube.Search
