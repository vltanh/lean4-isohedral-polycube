module

public import IsohedralPolycube.TranslationMinimum

@[expose] public section
noncomputable section

namespace IsohedralPolycube

open Set Metric

/-- In every occupied voxel, the open ball of radius one half about its centre
lies inside the interior of the centred polycube. -/
theorem voxel_ball_subset_interior {s : Finset Z3} {a : Z3} (ha : a ∈ s) :
    ball (zvec a - centre s) (1/2) ⊆ interior (shape s) := by
  apply Set.Subset.trans _ (interior_maximal (Search.openVoxels_subset_shape s)
    (Search.isOpen_openVoxels s))
  intro x hx
  refine ⟨a, ha, fun k => ?_⟩
  have h : ‖x - (zvec a - centre s)‖ < 1/2 := by
    simpa [mem_ball, dist_eq_norm] using hx
  have hc : |(x - (zvec a - centre s)) k| ≤ ‖x - (zvec a - centre s)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - (zvec a - centre s)) k
  change |x k + (centre s) k - (a k : ℝ)| < 1/2
  calc
    _ = |x k - ((a k : ℝ) - (centre s) k)| := by congr 1 <;> ring
    _ < _ := hc.trans_lt h

/-- Only finitely many rigid copies in an interior-disjoint packing of a
polycube can meet a given closed ball. The placements may have arbitrary
orientations, and the family need not cover space. -/
theorem finite_tiles_meeting_closedBall (P : Polycube) {I : Type*} (g : I → Rigid)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (g i '' shape P.cells))
      (interior (g j '' shape P.cells))) (R : ℝ) :
    {i | ((g i '' shape P.cells) ∩ closedBall 0 R).Nonempty}.Finite := by
  classical
  obtain ⟨a, ha⟩ := P.nonempty
  let p := zvec a - centre P.cells
  let c (i : I) := g i p
  have ballin : ball p (1/2) ⊆ interior (shape P.cells) := voxel_ball_subset_interior ha
  have hp : p ∈ shape P.cells := interior_subset (ballin (mem_ball_self (by norm_num)))
  have contains (i : I) : ball (c i) (1/2) ⊆ interior (g i '' shape P.cells) := by
    change ball (g i p) (1/2) ⊆ interior ((g i).toHomeomorph '' shape P.cells)
    rw [← (g i).toHomeomorph.image_interior, ← (g i).image_ball p]
    exact Set.image_mono ballin
  have sep {i j : I} (hne : i ≠ j) : (1/2 : ℝ) ≤ dist (c i) (c j) := by
    by_contra! h
    exact Set.disjoint_left.mp (pack i j hne)
      (contains i (mem_ball_self (by norm_num))) (contains j h)
  let hits := {i | ((g i '' shape P.cells) ∩ closedBall 0 R).Nonempty}
  have bounded {i : I} (hi : i ∈ hits) : c i ∈ closedBall 0 (R + 4*(P.cells.card : ℝ)) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hR⟩ := hi
    change dist (g i p) 0 ≤ _
    calc
      _ ≤ dist (g i p) (g i x) + dist (g i x) 0 := dist_triangle _ _ _
      _ = dist p x + dist (g i x) 0 := by rw [(g i).dist_eq]
      _ ≤ _ := by
        have hpx := norm_sub_le p x
        rw [dist_eq_norm p x]
        change dist (g i x) 0 ≤ R at hR
        linarith [P.shape_norm_le hp, P.shape_norm_le hx]
  obtain ⟨net, hfin, hnet⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : V) (R + 4*(P.cells.card : ℝ))).totallyBounded
    (1/4) (by norm_num)
  have near (i : hits) : ∃ v : net, dist (c i.val) v.val < 1/4 := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hnet (bounded i.property))
    obtain ⟨hvn, hd⟩ := Set.mem_iUnion.mp hv
    exact ⟨⟨v,hvn⟩,hd⟩
  choose code close using near
  letI : Finite net := hfin.to_subtype
  change Finite hits
  apply Finite.of_injective code
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have h1 := close i
  have h2 := close j
  rw [hij] at h1
  have triangle := dist_triangle_right (c i.val) (c j.val) (code j).val
  linarith [sep hne]

/-- The full subgroup of isometries that induce permutations of the indexed
tiles. Distinct placements, partial contacts and reflections are allowed. -/
def tilingSymmetryGroup {I : Type*} (T : I → Set V) : Subgroup Rigid where
  carrier := {g | ∃ σ : Equiv.Perm I, ∀ i, g '' T i = T (σ i)}
  one_mem' := by
    refine ⟨Equiv.refl _, fun i => ?_⟩
    change id '' T i = T i
    exact Set.image_id _
  mul_mem' := by
    rintro g h ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨τ.trans σ, fun i => ?_⟩
    change (fun x => g (h x)) '' T i = T (σ (τ i))
    rw [← Set.image_image g h (T i), hτ, hσ]
  inv_mem' := by
    rintro g ⟨σ, hσ⟩
    refine ⟨σ.symm, fun i => ?_⟩
    have hi : g '' T (σ.symm i) = T i := by simpa using hσ (σ.symm i)
    rw [← hi, Set.image_image]
    change (fun x => g.symm (g x)) '' T (σ.symm i) = T (σ.symm i)
    simp

/-- Every point is within twice the number of voxels of the origin orbit of
the actual symmetry group. The same tiling is locally finite in closed balls. -/
theorem isohedral_tiling_orbit_geometry (P : Polycube)
    (h : HasIsohedralTiling (shape P.cells)) :
    ∃ (I : Type) (T : I → Set V) (base : I), T base = shape P.cells ∧
      (∀ x : V, ∃ g ∈ tilingSymmetryGroup T,
        dist x (g 0) ≤ 2 * (P.cells.card : ℝ)) ∧
      (∀ R : ℝ, {i | (T i ∩ closedBall 0 R).Nonempty}.Finite) ∧
      (∀ x : V, ∃ g ∈ tilingSymmetryGroup T, x ∈ g '' shape P.cells) ∧
      (∀ g ∈ tilingSymmetryGroup T, ∀ k ∈ tilingSymmetryGroup T,
        g '' shape P.cells ≠ k '' shape P.cells →
        Disjoint (interior (g '' shape P.cells)) (interior (k '' shape P.cells))) ∧
      (∀ v : V, v ≠ 0 → slide v ∈ tilingSymmetryGroup T → 1 ≤ ‖v‖) := by
  classical
  obtain ⟨I, T, base, hb, hc, hp, ht⟩ := h
  choose g σ hbase hperm using ht
  have image (i : I) : g i '' shape P.cells = T i := by
    rw [← hb, hperm, hbase]
  refine ⟨I,T,base,hb,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i, hxi⟩ := hc x
    rw [← image i] at hxi
    obtain ⟨y,hy,rfl⟩ := hxi
    refine ⟨g i, ⟨σ i, hperm i⟩, ?_⟩
    simpa only [(g i).dist_eq, dist_eq_norm, sub_zero] using P.shape_norm_le hy
  · intro R
    have pack : ∀ i j, i ≠ j → Disjoint (interior (g i '' shape P.cells))
        (interior (g j '' shape P.cells)) := by simpa only [image] using hp
    simpa only [image] using finite_tiles_meeting_closedBall P g pack R
  · intro x
    obtain ⟨i, hi⟩ := hc x
    exact ⟨g i, ⟨σ i,hperm i⟩, (image i).symm ▸ hi⟩
  · rintro f ⟨τ,hτ⟩ k ⟨υ,hυ⟩
    rw [← hb, hτ, hυ]
    intro hne
    exact hp _ _ (fun hEq => hne (congrArg T hEq))
  · rintro v hv ⟨τ,hτ⟩
    exact tiling_translation_minimum P T base hb hp v hv ⟨τ base,(hτ base).symm⟩

end IsohedralPolycube
