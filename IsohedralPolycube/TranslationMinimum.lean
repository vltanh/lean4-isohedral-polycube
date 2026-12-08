module

public import IsohedralPolycube.FrameBounds
public import IsohedralPolycube.VoxelPacking

@[expose] public section

noncomputable section

namespace IsohedralPolycube

private theorem voxel_midpoints {s : Finset Z3} {a : Z3} (ha : a ∈ s) {v : V}
    (h : ‖v‖ < 1) :
    let c := zvec a - centre s
    c + (1/2 : ℝ) • v ∈ interior (shape s) ∧ c - (1/2 : ℝ) • v ∈ interior (shape s) := by
  have half (k : Axis) : |(1/2 : ℝ) * v k| < 1/2 := by
    have e : |v k| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have into : Search.openVoxels s ⊆ interior (shape s) :=
    interior_maximal (Search.openVoxels_subset_shape s) (Search.isOpen_openVoxels s)
  constructor
  · apply into
    refine ⟨a,ha,?_⟩
    intro k
    change |(a k : ℝ)-(centre s) k+(1/2 : ℝ)*v k+(centre s) k-(a k : ℝ)| < _
    calc
      _ = |(1/2 : ℝ)*v k| := by congr 1; ring
      _ < _ := half k
  · apply into
    refine ⟨a,ha,?_⟩
    intro k
    change |(a k : ℝ)-(centre s) k-(1/2 : ℝ)*v k+(centre s) k-(a k : ℝ)| < _
    calc
      _ = | -((1/2 : ℝ)*v k)| := by congr 1; ring
      _ < _ := by rw [abs_neg]; exact half k

/-- Two nonoverlapping translated copies of a nonempty voxel union have
translation distance at least the unit voxel width. The proof uses the
midpoint of the centres of a matching voxel in the two copies. -/
theorem disjoint_translation_norm_ge_one (s : Finset Z3) (hs : s.Nonempty) (v : V)
    (pack : Disjoint (interior (shape s)) (interior (translate v (shape s)))) :
    1 ≤ ‖v‖ := by
  by_contra! small
  obtain ⟨a,ha⟩ := hs
  obtain ⟨plus,minus⟩ := voxel_midpoints ha small
  let c := zvec a - centre s
  apply Set.disjoint_left.mp pack plus
  rw [interior_translate]
  refine ⟨c - (1/2:ℝ) • v, minus, ?_⟩
  change (c - (1/2:ℝ) • v) + v = c + (1/2:ℝ) • v
  ext i
  change (c i - (1/2:ℝ)*v i) + v i = c i + (1/2:ℝ)*v i
  ring

private theorem translation_fixing_shape {P : Polycube} {v : V}
    (fixed : translate v (shape P.cells) = shape P.cells) : v = 0 := by
  by_contra hv
  have nv := norm_pos_iff.mpr hv
  obtain ⟨a,ha⟩ := P.nonempty
  let c := zvec a - centre P.cells
  have hc : c ∈ shape P.cells := by
    refine ⟨a,ha,?_⟩
    change (zvec a-centre P.cells)+centre P.cells ∈ cube a
    rw [sub_add_cancel]
    intro k
    change |(a k:ℝ)-(a k:ℝ)| ≤ 1/2
    norm_num
  have orbit (m : ℕ) : c + (m:ℝ) • v ∈ shape P.cells := by
    induction m with
    | zero => simpa using hc
    | succ m ih =>
      rw [← fixed]
      refine ⟨c + (m:ℝ) • v, ih, ?_⟩
      change (c + (m:ℝ) • v) + v = c + ((m+1 : ℕ):ℝ) • v
      rw [Nat.cast_add_one, add_smul, one_smul, add_assoc]
  obtain ⟨m,hm⟩ := exists_nat_gt ((4*(P.cells.card:ℝ))/‖v‖)
  have drift := (div_lt_iff₀ nv).mp hm
  have bound : ‖(m:ℝ) • v‖ ≤ 4*(P.cells.card:ℝ) := calc
    _ = ‖(c+(m:ℝ) • v) - c‖ := by congr 1; abel
    _ ≤ ‖c+(m:ℝ) • v‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [P.shape_norm_le (orbit m), P.shape_norm_le hc]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg m)] at bound
  linarith

/-- In any interior-disjoint packing, every nonzero translation that carries
the specified polycube to a member of the packing has length at least one.
The collection need not already have a lattice or a transitive symmetry group. -/
theorem tiling_translation_minimum (P : Polycube) {ι : Type*} (T : ι → Set V)
    (base : ι) (hb : T base = shape P.cells)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (v : V) (hv : v ≠ 0) (image : ∃ j, T j = translate v (T base)) : 1 ≤ ‖v‖ := by
  obtain ⟨j,hj⟩ := image
  by_cases eq : base = j
  · subst j
    rw [hb] at hj
    exact (hv (translation_fixing_shape hj.symm)).elim
  · have h := pack base j eq
    rw [hj,hb] at h
    exact disjoint_translation_norm_ge_one P.cells P.nonempty v h

end IsohedralPolycube
