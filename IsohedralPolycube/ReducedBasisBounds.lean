module

public import IsohedralPolycube.ReducedRepresentatives
public import IsohedralPolycube.TranslationMinimum

@[expose] public section
noncomputable section

namespace IsohedralPolycube

/-- The orthonormal coordinates of a size-reduced basis in dimension three.
The entries above the diagonal are Gram–Schmidt coefficients before
multiplication by the corresponding positive diagonal lengths. -/
structure ReducedTriangularCoordinates (B : V ≃ₗ[ℝ] V) where
  orthogonal : V ≃ₗᵢ[ℝ] V
  r₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  small_a : |a| ≤ 1/2
  small_b : |b| ≤ 1/2
  small_c : |c| ≤ 1/2
  row₀ : ∀ x, orthogonal.symm (B x) 0 = r₀ * (x 0 + a*x 1 + b*x 2)
  row₁ : ∀ x, orthogonal.symm (B x) 1 = r₁ * (x 1 + c*x 2)
  row₂ : ∀ x, orthogonal.symm (B x) 2 = r₂ * x 2

private theorem coord_abs_le (x : V) (i : Axis) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem sq_norm_bound (x : V) {D : ℝ} (bound : ∀ k : Axis, |x k| ≤ D) :
    ‖x‖^2 ≤ 3*D^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have sq (i : Axis) := sq_le_sq' (abs_le.mp (bound i)).1 (abs_le.mp (bound i)).2
  calc
    _ ≤ ∑ _i : Axis, D^2 := Finset.sum_le_sum (fun i _ => sq i)
    _ = _ := by simp [Axis, Fin.sum_univ_succ] <;> ring

private theorem column_norm (j : Axis) : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_single, norm_one]

private theorem half_product {a x X : ℝ} (ha : |a| ≤ 1/2) (hx : |x| ≤ X) :
    |a*x| ≤ (1/2)*X := by
  rw [abs_mul]
  exact mul_le_mul ha hx (abs_nonneg _) (by norm_num)

private theorem remove_diagonal {r t : ℝ} (hr : 3/4 ≤ r) (ht : |r*t| ≤ 1) :
    |t| ≤ 4/3 := by
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg t)]

/-- The manuscript's projected-shortest inequalities and volume bound suffice
for both numerical Frobenius estimates. The inverse estimate uses backward
substitution in the three triangular rows. -/
theorem ReducedTriangularCoordinates.frobenius {B : V ≃ₗ[ℝ] V}
    (H : ReducedTriangularCoordinates B) (n : ℕ)
    (first : 1 ≤ H.r₀) (pos₁ : 0 ≤ H.r₁) (pos₂ : 0 ≤ H.r₂)
    (next₁ : 3*H.r₀^2 ≤ 4*H.r₁^2) (next₂ : 3*H.r₁^2 ≤ 4*H.r₂^2)
    (volume : H.r₀*H.r₁*H.r₂ ≤ 48*(n : ℝ)) :
    (∑ j : Axis, ‖B (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(n : ℝ))^2 ∧
    (∑ j : Axis, ‖B.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2 := by
  obtain ⟨l₀,l₁,l₂,u₀,u₁,u₂⟩ := gramBounds _ _ _ _ first pos₁ pos₂ next₁ next₂ volume
  let e (j : Axis) : V := EuclideanSpace.single j (1 : ℝ)
  have forward (j : Axis) : ‖B (e j)‖^2 ≤ 3*(172*(n : ℝ))^2 := by
    let x := e j
    let y := H.orthogonal.symm (B x)
    have unit (k : Axis) : |x k| ≤ 1 := (coord_abs_le x k).trans_eq (column_norm j)
    have ha := half_product H.small_a (unit 1)
    have hb := half_product H.small_b (unit 2)
    have hc := half_product H.small_c (unit 2)
    have add₀ : |x 0 + H.a*x 1 + H.b*x 2| ≤ 2 := by
      linarith [abs_add_le (x 0 + H.a*x 1) (H.b*x 2), abs_add_le (x 0) (H.a*x 1),unit 0]
    have add₁ : |x 1 + H.c*x 2| ≤ 2 := by
      linarith [abs_add_le (x 1) (H.c*x 2),unit 1]
    have product {r z : ℝ} (hr : 3/4 ≤ r) (hu : r ≤ 86*(n : ℝ)) (hz : |z| ≤ 2) :
        |r*z| ≤ 172*(n : ℝ) := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ r)]
      linarith [mul_le_mul hu hz (abs_nonneg z) (by positivity : 0 ≤ 86*(n : ℝ))]
    have box (k : Axis) : |y k| ≤ 172*(n : ℝ) := by
      fin_cases k
      · change |H.orthogonal.symm (B x) 0| ≤ _
        rw [H.row₀]
        exact product l₀ u₀ add₀
      · change |H.orthogonal.symm (B x) 1| ≤ _
        rw [H.row₁]
        exact product l₁ u₁ add₁
      · change |H.orthogonal.symm (B x) 2| ≤ _
        rw [H.row₂]
        exact product l₂ u₂ ((unit 2).trans (by norm_num))
    simpa only [y,x,LinearIsometryEquiv.norm_map] using sq_norm_bound y box
  have backward (j : Axis) : ‖B.symm (e j)‖^2 ≤ 27 := by
    let x := B.symm (e j)
    have unit (k : Axis) : |H.orthogonal.symm (B x) k| ≤ 1 := by
      apply (coord_abs_le _ _).trans
      simp only [x, B.apply_symm_apply, LinearIsometryEquiv.norm_map]
      exact (column_norm j).le
    have top := unit 0
    have mid := unit 1
    have bot := unit 2
    rw [H.row₀] at top
    rw [H.row₁] at mid
    rw [H.row₂] at bot
    have x₂ := remove_diagonal l₂ bot
    have x₁ : |x 1| ≤ 2 := calc
      _ = |(x 1 + H.c*x 2) + -(H.c*x 2)| := by congr 1 <;> ring
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_neg]
        linarith [remove_diagonal l₁ mid, half_product H.small_c x₂])
    have x₀ : |x 0| ≤ 3 := calc
      _ = |((x 0 + H.a*x 1 + H.b*x 2) + -(H.b*x 2)) + -(H.a*x 1)| := by
        congr 1 <;> ring
      _ ≤ _ := by
        have h₀ := abs_add_le ((x 0 + H.a*x 1 + H.b*x 2) + -(H.b*x 2)) (-(H.a*x 1))
        have h₁ := abs_add_le (x 0 + H.a*x 1 + H.b*x 2) (-(H.b*x 2))
        rw [abs_neg] at h₀ h₁
        linarith [remove_diagonal l₀ top, half_product H.small_a x₁, half_product H.small_b x₂]
    have box (k : Axis) : |x k| ≤ 3 := by
      fin_cases k
      · exact x₀
      · change |x 1| ≤ 3
        linarith
      · change |x 2| ≤ 3
        linarith
    calc
      _ ≤ 3*(3 : ℝ)^2 := sq_norm_bound x box
      _ = _ := by norm_num
  constructor
  · calc
      _ ≤ ∑ _j : Axis, 3*(172*(n : ℝ))^2 := Finset.sum_le_sum (fun j _ => forward j)
      _ ≤ _ := by simp [Axis,Fin.sum_univ_succ] <;> nlinarith [sq_nonneg (n : ℝ)]
  · calc
      _ ≤ ∑ _j : Axis, (27 : ℝ) := Finset.sum_le_sum (fun j _ => backward j)
      _ ≤ _ := by norm_num [Axis,Fin.sum_univ_succ]

/-- A size-reduced projected lift of a shortest vector gives the adjacent
Gram–Schmidt length comparison. -/
private theorem projected_comparison {r t a : ℝ} (ha : |a| ≤ 1/2)
    (minimal : r^2 ≤ (r*a)^2 + t^2) : 3*r^2 ≤ 4*t^2 := by
  have sq := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr sq)]

/-- Orthogonal changes of coordinates have unit absolute determinant.
The triangular factor therefore computes the covolume of this basis. -/
theorem ReducedTriangularCoordinates.abs_det {B : V ≃ₗ[ℝ] V}
    (H : ReducedTriangularCoordinates B) :
    |LinearMap.det B.toLinearMap| = |H.r₀ * H.r₁ * H.r₂| := by
  classical
  let U := H.orthogonal.symm.toLinearIsometry
  let L := U.toLinearMap.comp B.toLinearMap
  let basis := (EuclideanSpace.basisFun Axis ℝ).toBasis
  have entry (i j : Axis) : LinearMap.toMatrix basis basis L i j =
      H.orthogonal.symm (B (EuclideanSpace.single j (1 : ℝ))) i := by
    simp only [LinearMap.toMatrix_apply, basis, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] <;> rfl
  have d : LinearMap.det L = H.r₀ * H.r₁ * H.r₂ := by
    rw [← LinearMap.det_toMatrix basis L, Matrix.det_fin_three]
    simp only [entry, H.row₀, H.row₁, H.row₂]
    norm_num [EuclideanSpace.single_apply] <;> ring
  have hu : |LinearMap.det U.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact U.normDet_eq_one
  calc
    _ = |LinearMap.det L| := by
      change _ = |LinearMap.det (U.toLinearMap.comp B.toLinearMap)|
      rw [LinearMap.det_comp, abs_mul, hu, one_mul]
    _ = _ := congrArg abs d

/-- Given a periodic tiling with its orbit action, determinant, and a
successively shortest, size-reduced basis, all numerical bounds required
by the search follow. Arbitrarily placed representatives are permitted. -/
theorem Frame.exists_crystal_of_projected_minima {q : ℕ} (F : Frame q) (P : Polycube)
    (small : q ≤ 48) (a : F.ActionTable (shape P.cells))
    (covers : ∀ x, ∃ j, x ∈ F.tile (shape P.cells) j)
    (packs : ∀ u v, u ≠ v → Disjoint (interior (F.tile (shape P.cells) u))
      (interior (F.tile (shape P.cells) v)))
    (det_eq : |LinearMap.det F.basis.toLinearMap| = (q*P.cells.card : ℕ))
    (H : ReducedTriangularCoordinates F.basis)
    (pos₀ : 0 ≤ H.r₀) (pos₁ : 0 ≤ H.r₁) (pos₂ : 0 ≤ H.r₂)
    (short₀ : H.r₀^2 ≤ (H.r₀*H.a)^2 + H.r₁^2)
    (short₁ : H.r₁^2 ≤ (H.r₁*H.c)^2 + H.r₂^2) : Nonempty (Crystal P) := by
  let v : Z3 := fun i => if i = 0 then 1 else 0
  let e : V := EuclideanSpace.single 0 (1 : ℝ)
  have vne : v ≠ 0 := by
    intro eq
    have he := congrFun eq 0
    norm_num [v] at he
  have ve : zvec v = e := by
    ext k
    fin_cases k <;> norm_num [v,e,zvec,EuclideanSpace.single_apply]
  have pair : (F.base,(0 : Z3)) ≠ (F.base,v) := fun eq => vne (congrArg Prod.snd eq).symm
  have baseTile (w : Z3) : F.tile (shape P.cells) (F.base,w) =
      translate (F.shift w) (shape P.cells) := by simp [Frame.tile]
  have disj := packs _ _ pair
  rw [baseTile,baseTile,F.shift_zero,translate_zero] at disj
  have first := disjoint_translation_norm_ge_one P.cells P.nonempty (F.shift v) disj
  have triangular : H.orthogonal.symm (F.basis e) = EuclideanSpace.single 0 H.r₀ := by
    ext i
    fin_cases i <;> simp [H.row₀,H.row₁,H.row₂,e,EuclideanSpace.single_apply]
  have nr : ‖F.shift v‖ = H.r₀ := by
    change ‖F.basis (zvec v)‖ = _
    rw [ve, ← H.orthogonal.symm.norm_map (F.basis e), triangular,
      EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg pos₀]
  rw [nr] at first
  have vol : H.r₀ * H.r₁ * H.r₂ ≤ 48*(P.cells.card : ℝ) := by
    have hd := H.abs_det
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg pos₀ pos₁) pos₂), det_eq] at hd
    rw [← hd, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (Nat.cast_nonneg _)
  obtain ⟨basis,inverse⟩ := H.frobenius P.cells.card first pos₁ pos₂
    (projected_comparison H.small_a short₀) (projected_comparison H.small_c short₁) vol
  exact F.exists_crystal_of_unbounded_representatives P small a covers packs det_eq basis inverse

end IsohedralPolycube
