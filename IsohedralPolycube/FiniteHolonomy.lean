module

public import IsohedralPolycube.TranslationLattice
public import IsohedralPolycube.TranslationOrbits
public import IsohedralPolycube.PointGroupOrder

@[expose] public section
noncomputable section

namespace IsohedralPolycube

/-- Taking the linear part of a rigid motion is multiplicative, even when
neither rigid motion fixes the origin. -/
def rigidLinearPart (G : Subgroup Rigid) : G →* (V ≃ₗᵢ[ℝ] V) where
  toFun g := g.val.toRealLinearIsometryEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change (1 : Rigid).toRealLinearIsometryEquiv x = x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    have e := g.val.toRealLinearIsometryEquiv.map_sub (h.val x) (h.val 0)
    change (g.val * h.val).toRealLinearIsometryEquiv x =
      g.val.toRealLinearIsometryEquiv (h.val.toRealLinearIsometryEquiv x)
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at e ⊢
    change g.val (h.val x) - g.val (h.val 0) =
      g.val (h.val x - h.val 0) - g.val 0
    rw [e]
    abel

private abbrev cartBasis := EuclideanSpace.basisFun Axis ℝ

/-- The order of a finite linear-part group divides 48 once its pure
translations form a full lattice. The trace can be computed in any basis:
orthogonality uses Cartesian coordinates and integrality uses the lattice basis. -/
theorem linear_part_order_dvd_48 (G : Subgroup Rigid)
    (finite : (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite)
    (B : V ≃ₗ[ℝ] V)
    (lattice : ∀ v : V, slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v) :
    Nat.card (rigidLinearPart G).range ∣ 48 := by
  classical
  let H := (rigidLinearPart G).range
  letI : Finite H := finite.to_subtype
  let action : H →* Module.End ℝ V := {
    toFun := fun h => h.val.toLinearEquiv.toLinearMap
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let σ := (LinearMap.toMatrixAlgEquiv cartBasis.toBasis).toMonoidHom.comp action
  have faithful : Function.Injective σ := by
    intro h k eq
    have same := (LinearMap.toMatrixAlgEquiv cartBasis.toBasis).injective eq
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    exact fun x => LinearMap.congr_fun same x
  have orth (h : H) : (σ h).transpose * σ h = 1 := by
    change (LinearMap.toMatrix cartBasis.toBasis cartBasis.toBasis
      h.val.toLinearEquiv.toLinearMap).transpose *
      LinearMap.toMatrix cartBasis.toBasis cartBasis.toBasis h.val.toLinearEquiv.toLinearMap = 1
    have hu := Matrix.mem_unitaryGroup_iff'.mp (h.val.toMatrix_mem_unitaryGroup cartBasis cartBasis)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  apply orthogonal_order_dvd_48 σ faithful orth
  intro h
  obtain ⟨g,hg⟩ := MonoidHom.mem_range.mp h.property
  let F : Frame 1 := ⟨B,fun _ => IsometryEquiv.refl _,0,rfl⟩
  obtain ⟨a,ha⟩ := F.coordinate_action G lattice g
  have forward (z : Z3) : h.val (B (zvec z)) = B (zvec (a z)) := by
    have e := ha 0 z
    rw [zero_add] at e
    rw [← hg]
    change g.val.toRealLinearIsometryEquiv (B (zvec z)) = B (zvec (a z))
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change g.val (B (zvec z)) = g.val 0 + B (zvec (a z)) at e
    rw [e]
    abel
  let b := cartBasis.toBasis.map B
  let unit (i k : Axis) : ℤ := if k=i then 1 else 0
  have basisUnit (i : Axis) : b i = B (zvec (unit i)) := by
    change B (cartBasis i) = B (zvec (unit i))
    congr 1
    ext k
    by_cases e : k = i
    · subst k
      simp [cartBasis, EuclideanSpace.basisFun_apply, zvec, unit]
    · simp [cartBasis, EuclideanSpace.basisFun_apply, zvec, unit, e, Ne.symm e]
  have repr (z : Z3) (i : Axis) : b.repr (B (zvec z)) i = (z i:ℝ) := by
    change cartBasis.toBasis.repr (B.symm (B (zvec z))) i = _
    rw [B.symm_apply_apply,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr] <;> rfl
  have diag (i : Axis) :
      LinearMap.toMatrix b b (action h) i i = (a (unit i) i : ℝ) := by
    rw [LinearMap.toMatrix_apply, basisUnit]
    change b.repr (h.val (B (zvec (unit i)))) i = _
    rw [forward,repr]
  refine ⟨∑ i : Axis, a (unit i) i,?_⟩
  change (LinearMap.toMatrix cartBasis.toBasis cartBasis.toBasis (action h)).trace = _
  rw [← LinearMap.trace_eq_matrix_trace ℝ cartBasis.toBasis,
    LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simpa only [Matrix.diag_apply,diag,Int.cast_sum]

/-- Finiteness of the linear parts suffices to produce the full translation
basis and at most 48 translation cosets of a properly discontinuous,
cocompact group of Euclidean motions in three dimensions. -/
theorem translation_lattice_of_finite_linear_parts (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (finite : (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite) :
    ∃ B : V ≃ₗ[ℝ] V,
      (∀ v : V, slide v ∈ G ↔ ∃ z : Z3, B (zvec z) = v) ∧
      (∃ r : Fin 48 → G, ∀ g : G, ∃ i z, g.val = slide (B (zvec z)) * (r i).val) := by
  classical
  let f := rigidLinearPart G
  let H := f.range
  letI : Finite H := finite.to_subtype
  letI := Fintype.ofFinite H
  have lift (h : H) : ∃ g : G, f g = h.val := MonoidHom.mem_range.mp h.property
  choose r hr using lift
  have all (g : G) : ∃ h : H,
      g.val.toRealLinearIsometryEquiv = (r h).val.toRealLinearIsometryEquiv := by
    refine ⟨f.rangeRestrict g, ?_⟩
    have eq := (hr (f.rangeRestrict g)).symm
    change f g = f (r (f.rangeRestrict g)) at eq
    exact eq
  obtain ⟨B,lattice,reps,cover⟩ := translation_lattice_of_covering_linear_parts
    G proper dense ⟨r,all⟩
  have card : Fintype.card H ≤ 48 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd (by decide) (linear_part_order_dvd_48 G finite B lattice)
  let e := Fintype.equivFin H
  let decode (i : Fin 48) : H := if h : i.val < Fintype.card H then e.symm ⟨i.val,h⟩ else 1
  have onto (h : H) : ∃ i, decode i = h := by
    let i : Fin 48 := ⟨(e h).val, (e h).isLt.trans_le card⟩
    refine ⟨i,?_⟩
    simp [i,decode,(e h).isLt]
  refine ⟨B,lattice,fun i => reps (decode i),?_⟩
  intro g
  obtain ⟨h,z,hz⟩ := cover g
  obtain ⟨i,hi⟩ := onto h
  refine ⟨i, z, ?_⟩
  change g.val = slide (B (zvec z)) * (reps (decode i)).val
  rw [hi]
  exact hz

end IsohedralPolycube
