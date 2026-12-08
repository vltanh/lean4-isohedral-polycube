module

public import IsohedralPolycube.ReducedBasisBounds

@[expose] public section
noncomputable section

namespace IsohedralPolycube

open Set MeasureTheory Filter
open scoped ENNReal Pointwise

private def box (t : Axis → ℝ → Set ℝ) (p : V) : Set V :=
  WithLp.ofLp ⁻¹' (univ.pi (fun k => t k (p k)))

private def closedVoxel (p : V) := box (fun _ t => Icc (t-1/2) (t+1/2)) p
private def openVoxel (p : V) := box (fun _ t => Ioo (t-1/2) (t+1/2)) p

private theorem boxes_measure (p : V) :
    volume (closedVoxel p) = 1 ∧ volume (openVoxel p) = 1 := by
  have closed (k : Axis) : MeasurableSet (Icc (p k-1/2) (p k+1/2)) := measurableSet_Icc
  have opened (k : Axis) : MeasurableSet (Ioo (p k-1/2) (p k+1/2)) := measurableSet_Ioo
  have length (t : ℝ) : (t+1/2)-(t-1/2) = 1 := by ring
  constructor
  · rw [closedVoxel,box,(PiLp.volume_preserving_ofLp Axis).measure_preimage
        ((MeasurableSet.pi Set.countable_univ (fun k _ => closed k)).nullMeasurableSet),
      volume_pi,Measure.pi_pi]
    simp only [Real.volume_Icc, length, ENNReal.ofReal_one, Finset.prod_const_one]
  · rw [openVoxel,box,(PiLp.volume_preserving_ofLp Axis).measure_preimage
        ((MeasurableSet.pi Set.countable_univ (fun k _ => opened k)).nullMeasurableSet),
      volume_pi,Measure.pi_pi]
    simp only [Real.volume_Ioo, length, ENNReal.ofReal_one, Finset.prod_const_one]

private theorem voxel_closed (p : V) : IsClosed (closedVoxel p) := by
  have eqn : closedVoxel p = ⋂ k : Axis, {x : V | x k ∈ Icc (p k-1/2) (p k+1/2)} := by
    ext x
    simp only [closedVoxel, box, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_iInter, Set.mem_setOf_eq]
  rw [eqn]
  exact isClosed_iInter fun k => isClosed_Icc.preimage (by fun_prop : Continuous (fun x : V => x k))

private theorem voxel_open (p : V) : IsOpen (openVoxel p) := by
  have eqn : openVoxel p = ⋂ k : Axis, {x : V | x k ∈ Ioo (p k-1/2) (p k+1/2)} := by
    ext x
    simp [openVoxel,box,Set.mem_pi]
  rw [eqn]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : V => x k))

private theorem open_subset_closed (p : V) : openVoxel p ⊆ closedVoxel p := by
  intro x hx k hk
  exact ⟨(hx k hk).1.le,(hx k hk).2.le⟩

private theorem voxels_ae (p : V) : openVoxel p =ᵐ[volume] closedVoxel p :=
  ae_eq_of_subset_of_measure_ge (open_subset_closed p) (by rw [(boxes_measure p).1,(boxes_measure p).2])
    (voxel_open p).measurableSet.nullMeasurableSet (by rw [(boxes_measure p).1]; simp)

private theorem shape_union (s : Finset Z3) :
    shape s = ⋃ a : {a // a ∈ s}, closedVoxel (zvec a.val-centre s) := by
  ext x
  constructor
  · rintro ⟨a,ha,hx⟩
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩, ?_⟩
    intro k _
    have h := abs_le.mp (hx k)
    change -(1/2 : ℝ) ≤ x k + (centre s) k - (a k : ℝ) ∧
      x k + (centre s) k - (a k : ℝ) ≤ 1/2 at h
    change ((a k : ℝ)-(centre s) k)-1/2 ≤ x k ∧ x k ≤ ((a k : ℝ)-(centre s) k)+1/2
    constructor <;> linarith
  · intro hx
    obtain ⟨⟨a,ha⟩,h⟩ := Set.mem_iUnion.mp hx
    refine ⟨a,ha,fun k => ?_⟩
    have hh := h k (Set.mem_univ k)
    change ((a k : ℝ)-(centre s) k)-1/2 ≤ x k ∧ x k ≤ ((a k : ℝ)-(centre s) k)+1/2 at hh
    change |x k + (centre s) k - (a k : ℝ)| ≤ 1/2
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem shape_closed (s : Finset Z3) : IsClosed (shape s) := by
  rw [shape_union]
  exact isClosed_iUnion_of_finite (fun a => voxel_closed _)

private theorem distinct_open_voxels {s : Finset Z3} {a b : Z3} (hab : a ≠ b) :
    Disjoint (openVoxel (zvec a - centre s)) (openVoxel (zvec b - centre s)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hab
  funext k
  have h₁ := hx k (Set.mem_univ k)
  have h₂ := hy k (Set.mem_univ k)
  change ((a k : ℝ) - (centre s) k) - 1/2 < x k ∧ x k < ((a k : ℝ) - (centre s) k) + 1/2 at h₁
  change ((b k : ℝ) - (centre s) k) - 1/2 < x k ∧ x k < ((b k : ℝ) - (centre s) k) + 1/2 at h₂
  have lo : a k < b k + 1 := by exact_mod_cast (show (a k : ℝ) < (b k : ℝ)+1 by linarith)
  have hi : b k < a k + 1 := by exact_mod_cast (show (b k : ℝ) < (a k : ℝ)+1 by linarith)
  omega

/-- The volume of the explicit union of unit voxels is its voxel count,
including all boundary faces. -/
theorem volume_shape (s : Finset Z3) : volume (shape s) = (s.card : ℝ≥0∞) := by
  classical
  rw [shape_union]
  have pair : Pairwise (fun a b : {a // a ∈ s} =>
      AEDisjoint volume (closedVoxel (zvec a.val-centre s)) (closedVoxel (zvec b.val-centre s))) := by
    intro a b h
    exact ((distinct_open_voxels (fun e => h (Subtype.ext e))).aedisjoint).congr
      (voxels_ae _).symm (voxels_ae _).symm
  rw [measure_iUnion₀ pair (fun i => (voxel_closed _).measurableSet.nullMeasurableSet),tsum_fintype]
  simp [fun i : {a // a ∈ s} => (boxes_measure (zvec i.val - centre s)).1]

private theorem interior_shape_ae (s : Finset Z3) : interior (shape s) =ᵐ[volume] shape s := by
  let U := ⋃ a : {a // a ∈ s}, openVoxel (zvec a.val - centre s)
  have aeU : U =ᵐ[volume] shape s := by
    rw [shape_union]
    exact Filter.EventuallyEqSet.iUnion (fun a => voxels_ae _)
  have into : U ⊆ interior (shape s) := by
    apply interior_maximal _ (isOpen_iUnion (fun a => voxel_open _))
    rw [shape_union]
    exact Set.iUnion_mono (fun a => open_subset_closed _)
  filter_upwards [aeU] with x hx
  exact propext ⟨fun h => interior_subset h,fun h => into (Eq.mpr hx h)⟩

private theorem rigid_preserves_measure (g : Rigid) : MeasurePreserving g volume volume := by
  have linear := g.toRealLinearIsometryEquiv.measurePreserving
  have mp := (measurePreserving_add_right (volume : Measure V) (g 0)).comp linear
  apply mp.congr g.continuous.measurable
  filter_upwards with x
  change g.toRealLinearIsometryEquiv x + g 0 = g x
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_add_cancel]

private theorem rigid_volume (g : Rigid) (S : Set V) : volume (g '' S) = volume S := by
  change volume (g.toEquiv '' S) = _
  rw [g.toEquiv.image_eq_preimage_symm]
  exact (rigid_preserves_measure g.symm).measure_preimage_emb g.symm.toHomeomorph.measurableEmbedding S

private theorem interior_rigid_ae (g : Rigid) (s : Finset Z3) :
    interior (g '' shape s) =ᵐ[volume] g '' shape s := by
  change interior (g.toHomeomorph '' shape s) =ᵐ[volume] g.toHomeomorph '' shape s
  rw [← g.toHomeomorph.image_interior, g.toHomeomorph.image_eq_preimage_symm,
    g.toHomeomorph.image_eq_preimage_symm]
  have h := (rigid_preserves_measure g.symm).quasiMeasurePreserving.ae (interior_shape_ae s)
  exact h

private def unitCell : Set V := WithLp.ofLp ⁻¹' (univ.pi (fun _ : Axis => Ico (0 : ℝ) 1))

private theorem unitCell_measure : volume unitCell = 1 := by
  rw [unitCell,(PiLp.volume_preserving_ofLp Axis).measure_preimage
    ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).nullMeasurableSet),
    volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

/-- In any full-rank lattice tiling by q representatives, the determinant of
the basis equals q times the volume of one polycube. This uses coverage and
disjoint interiors, without any norm, crystallographic symmetry or covolume
hypotheses. -/
theorem Frame.det_eq_of_cover_pack {q : ℕ} (F : Frame q) (P : Polycube)
    (covers : ∀ x, ∃ j, x ∈ F.tile (shape P.cells) j)
    (packs : ∀ u v, u ≠ v → Disjoint (interior (F.tile (shape P.cells) u))
      (interior (F.tile (shape P.cells) v))) :
    |LinearMap.det F.basis.toLinearMap| = (q*P.cells.card : ℕ) := by
  classical
  let f : Z3 →+ V := { toFun := F.shift, map_zero' := F.shift_zero, map_add' := F.shift_add }
  let L := f.range
  let mk (z : Z3) : L := f.rangeRestrict z
  have onto : Function.Surjective mk := f.rangeRestrict_surjective
  letI : Countable L := onto.countable
  let S := shape P.cells
  let W := ⋃ i : Fin q, F.rep S i
  have measW : MeasurableSet W := MeasurableSet.iUnion (fun i =>
    ((F.move i).toHomeomorph.isClosedMap S (shape_closed _)).measurableSet)
  have tileRigid (i : Fin q) (z : Z3) : F.tile S (i,z) =
      ((F.move i).trans (slide (F.shift z))) '' shape P.cells := by
    change slide (F.shift z) '' (F.move i '' S) = _
    rw [Set.image_image] <;> rfl
  have aePack (i j : Fin q) (u v : Z3) (ne : (i,u) ≠ (j,v)) :
      AEDisjoint volume (F.tile S (i,u)) (F.tile S (j,v)) := by
    apply (packs _ _ ne).aedisjoint.congr
    · rw [tileRigid]
      exact (interior_rigid_ae _ _).symm
    · rw [tileRigid]
      exact (interior_rigid_ae _ _).symm
  have volW : volume W = (q*P.cells.card : ℕ) := by
    have disj : Pairwise (fun i j : Fin q => AEDisjoint volume (F.rep S i) (F.rep S j)) := by
      intro i j hij
      simpa only [Frame.tile,F.shift_zero,translate_zero] using
        aePack i j 0 0 (fun e => hij (congrArg Prod.fst e))
    change volume (⋃ i : Fin q, F.rep S i) = _
    rw [measure_iUnion₀ disj (fun i => ((F.move i).toHomeomorph.isClosedMap S
      (shape_closed _)).measurableSet.nullMeasurableSet),tsum_fintype]
    simp [Frame.rep,S,rigid_volume,volume_shape,Nat.cast_mul]
  have images (z : Z3) : mk z +ᵥ W = ⋃ i : Fin q, F.tile S (i,z) := by
    change (fun x : V => F.shift z + x) '' (⋃ i : Fin q, F.rep S i) = _
    rw [Set.image_iUnion]
    apply Set.iUnion_congr
    intro i
    change (fun x : V => F.shift z+x) '' F.rep S i = (fun x : V => x+F.shift z) '' F.rep S i
    simp_rw [add_comm (F.shift z)]
  have domainW : IsAddFundamentalDomain L W volume := by
    refine ⟨measW.nullMeasurableSet, ?_, ?_⟩
    · apply Filter.Eventually.of_forall
      intro x
      obtain ⟨⟨i,z⟩,y,hy,he⟩ := covers x
      change y + F.shift z = x at he
      refine ⟨-(mk z), ?_⟩
      change -(F.shift z) + x ∈ W
      have e : -(F.shift z) + x = y := by rw [← he]; abel
      rw [e]
      exact Set.mem_iUnion.mpr ⟨i,hy⟩
    · intro u v huv
      obtain ⟨a,rfl⟩ := onto u
      obtain ⟨b,rfl⟩ := onto v
      change AEDisjoint volume (mk a +ᵥ W) (mk b +ᵥ W)
      rw [images,images,AEDisjoint.iUnion_left_iff]
      intro i
      rw [AEDisjoint.iUnion_right_iff]
      intro j
      exact aePack i j a b (fun eq => huv (congrArg mk (congrArg Prod.snd eq)))
  have cellPre : F.cell = F.basis.symm ⁻¹' unitCell := by
    ext x
    simp [Frame.cell,unitCell,Set.mem_pi]
  have domainCell : IsAddFundamentalDomain L F.cell volume := by
    apply IsAddFundamentalDomain.mk'
    · rw [cellPre]
      have cont : Continuous F.basis.symm := F.basis.symm.toLinearMap.continuous_of_finiteDimensional
      exact (((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).preimage
        (PiLp.volume_preserving_ofLp Axis).measurable).preimage cont.measurable).nullMeasurableSet
    · intro x
      have floorShift (z : Z3) (hz : F.shift z + x ∈ F.cell) (k : Axis) :
          ⌊F.basis.symm x k⌋ + z k = 0 := by
        have he : F.basis.symm (F.shift z + x) = F.basis.symm x + zvec z := by
          simp [Frame.shift,add_comm]
        have eq := Int.floor_eq_zero_iff.mpr (hz k)
        rw [he] at eq
        change ⌊F.basis.symm x k + (z k : ℝ)⌋ = 0 at eq
        rwa [Int.floor_add_intCast] at eq
      obtain ⟨w,hw⟩ := F.reduce_cell x
      have minus : F.shift (-w) = -F.shift w := by
        simpa only [zero_sub,F.shift_zero] using F.shift_sub 0 w
      have hm : F.shift (-w) + x ∈ F.cell := by
        rw [minus,add_comm,←sub_eq_add_neg]
        exact hw
      refine ⟨mk (-w),hm,?_⟩
      intro u hu
      obtain ⟨v,rfl⟩ := onto u
      apply congrArg mk
      funext k
      have h₁ := floorShift v hu k
      have h₂ := floorShift (-w) hm k
      exact add_left_cancel (h₁.trans h₂.symm)
  have volCell : volume F.cell = ENNReal.ofReal |LinearMap.det F.basis.toLinearMap| := by
    rw [cellPre,volume.addHaar_preimage_linearEquiv,unitCell_measure,mul_one] <;> rfl
  have equal := domainCell.measure_eq domainW
  rw [volCell,volW] at equal
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal equal

/-- A reduced periodic orbit presentation needs no determinant or numerical
bounds as extra inputs. The two projected shortest-lift inequalities suffice. -/
theorem Frame.exists_crystal_of_reduced_periodic_tiling {q : ℕ} (F : Frame q) (P : Polycube)
    (small : q ≤ 48) (a : F.ActionTable (shape P.cells))
    (covers : ∀ x, ∃ j, x ∈ F.tile (shape P.cells) j)
    (packs : ∀ u v, u ≠ v → Disjoint (interior (F.tile (shape P.cells) u))
      (interior (F.tile (shape P.cells) v)))
    (H : ReducedTriangularCoordinates F.basis)
    (pos₀ : 0 ≤ H.r₀) (pos₁ : 0 ≤ H.r₁) (pos₂ : 0 ≤ H.r₂)
    (short₀ : H.r₀^2 ≤ (H.r₀*H.a)^2 + H.r₁^2)
    (short₁ : H.r₁^2 ≤ (H.r₁*H.c)^2 + H.r₂^2) : Nonempty (Crystal P) :=
  F.exists_crystal_of_projected_minima P small a covers packs
    (F.det_eq_of_cover_pack P covers packs) H pos₀ pos₁ pos₂ short₀ short₁

end IsohedralPolycube
