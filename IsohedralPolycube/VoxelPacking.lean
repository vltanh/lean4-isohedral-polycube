module

public import IsohedralPolycube.Membership

@[expose] public section

namespace IsohedralPolycube.Search

open Set

/-- The union of the strict interiors of the explicitly listed, centred voxels is open. -/
theorem isOpen_openVoxels (s : Finset Z3) : IsOpen (openVoxels s) := by
  let slab (z : Z3) (k : Axis) : Set V :=
    {x | |x k + (centre s) k - (z k : ℝ)| < 1/2}
  have hs : openVoxels s = ⋃ z : {z // z ∈ s}, ⋂ k : Axis, slab z.val k := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩, Set.mem_iInter.mpr hx⟩
    · intro hx
      obtain ⟨z, h⟩ := Set.mem_iUnion.mp hx
      have hk : ∀ k, x ∈ slab z.val k := Set.mem_iInter.mp h
      exact ⟨z.val, z.property, hk⟩
  rw [hs]
  apply isOpen_iUnion
  intro z
  apply isOpen_iInter_of_finite
  intro k
  exact isOpen_lt (by fun_prop : Continuous (fun x : V => |x k + (centre s) k - (z.val k : ℝ)|))
    continuous_const

/-- Every point strictly inside a listed voxel belongs to the centred polycube. -/
theorem openVoxels_subset_shape (s : Finset Z3) : openVoxels s ⊆ shape s := by
  rintro x ⟨z, hz, h⟩
  exact ⟨z, hz, fun k => (h k).le⟩

/-- A boundary point of any listed closed voxel is a limit of points in its open voxel.
The segment from the voxel centre provides the approximation, including at edges and corners. -/
theorem shape_subset_closure_openVoxels (s : Finset Z3) : shape s ⊆ closure (openVoxels s) := by
  rintro x ⟨z, hz, hx⟩
  let base : V := zvec z - centre s
  let path : ℝ → V := fun t => base + t • (x - base)
  have cont : Continuous path := by
    dsimp [path]
    fun_prop
  have hbase (k : Axis) : base k = (z k : ℝ) - (centre s) k := rfl
  have mem : path '' Ioo (0 : ℝ) 1 ⊆ openVoxels s := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨z, hz, ?_⟩
    intro k
    have hc : |x k + (centre s) k - (z k : ℝ)| ≤ 1/2 := hx k
    have eqn : path t k + (centre s) k - (z k : ℝ) =
        t * (x k + (centre s) k - (z k : ℝ)) := by
      change base k + t * (x k - base k) + (centre s) k - (z k : ℝ) = _
      simp only [hbase]
      ring
    rw [eqn, abs_mul, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hc ht.1.le).trans_lt (by linarith [ht.2])
  have endpoint : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have heq : path 1 = x := by dsimp [path]; rw [one_smul]; abel
  exact closure_mono mem (image_closure_subset_closure_image cont ⟨1, endpoint, heq⟩)

private theorem disjoint_of_open_parts {X : Type*} [TopologicalSpace X] {U V' P Q : Set X}
    (hU : IsOpen U) (hV : IsOpen V') (hUP : U ⊆ P) (hVQ : V' ⊆ Q)
    (hP : P ⊆ closure U) (hQ : Q ⊆ closure V') :
    Disjoint U V' ↔ Disjoint (interior P) (interior Q) := by
  constructor
  · intro h
    apply Set.disjoint_left.mpr
    intro x hx hy
    let W := interior P ∩ interior Q
    have op : IsOpen W := isOpen_interior.inter isOpen_interior
    obtain ⟨y, hyW, hyU⟩ :=
      mem_closure_iff.mp (hP (interior_subset hx)) W op ⟨hx, hy⟩
    obtain ⟨z, hz, hzV⟩ :=
      mem_closure_iff.mp (hQ (interior_subset hyW.2)) (W ∩ U) (op.inter hU) ⟨hyW, hyU⟩
    exact Set.disjoint_left.mp h hz.2 hzV
  · intro h
    exact h.mono (interior_maximal hUP hU) (interior_maximal hVQ hV)

/-- For two arbitrary rigid placements of centred voxel unions, absence of a common
point strictly inside constituent voxels is equivalent to disjoint interiors of the
whole polycubes. The voxel lists may differ. -/
theorem rigid_disjoint_openVoxels_iff (s t : Finset Z3) (g h : Rigid) :
    Disjoint (g '' openVoxels s) (h '' openVoxels t) ↔
      Disjoint (interior (g '' shape s)) (interior (h '' shape t)) := by
  apply disjoint_of_open_parts
  · exact g.toHomeomorph.isOpenMap _ (isOpen_openVoxels s)
  · exact h.toHomeomorph.isOpenMap _ (isOpen_openVoxels t)
  · exact Set.image_mono (openVoxels_subset_shape s)
  · exact Set.image_mono (openVoxels_subset_shape t)
  · exact (Set.image_mono (shape_subset_closure_openVoxels s)).trans
      (image_closure_subset_closure_image g.continuous)
  · exact (Set.image_mono (shape_subset_closure_openVoxels t)).trans
      (image_closure_subset_closure_image h.continuous)

end IsohedralPolycube.Search
