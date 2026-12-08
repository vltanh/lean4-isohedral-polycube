module

public import IsohedralPolycube.LatticeMinima
public import IsohedralPolycube.ReducedBasisBounds

@[expose] public section
noncomputable section
namespace IsohedralPolycube

private theorem away_orthogonal (u v : V) (hu : u ≠ 0) :
    inner ℝ u (projectAway u v) = 0 := by
  simp only [projectAway,projectionCoeff,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hu] <;> ring

/-- Normalize the three successive orthogonal remainders of a reduced
basis. The two length comparisons become the inequalities used in the
search estimates. -/
theorem reduced_coordinates_of_columns (B : V ≃ₗ[ℝ] V)
    (reduced :
      let u := latticeColumn B 0
      let v := latticeColumn B 1
      let w := latticeColumn B 2
      ‖u‖ ≤ ‖v‖ ∧ ‖projectAway u v‖ ≤ ‖projectAway u w‖ ∧
        |projectionCoeff u v| ≤ 1/2 ∧ |projectionCoeff u w| ≤ 1/2 ∧
        |projectionCoeff (projectAway u v) (projectAway u w)| ≤ 1/2) :
    ∃ H : ReducedTriangularCoordinates B, 0 ≤ H.r₀ ∧ 0 ≤ H.r₁ ∧ 0 ≤ H.r₂ ∧
      H.r₀^2 ≤ (H.r₀*H.a)^2 + H.r₁^2 ∧ H.r₁^2 ≤ (H.r₁*H.c)^2 + H.r₂^2 := by
  let e (i : Axis) : V := EuclideanSpace.single i 1
  let u := latticeColumn B 0
  let v := latticeColumn B 1
  let w := latticeColumn B 2
  let s := projectAway u v
  let t := projectAway u w
  let l := projectAway s t
  let a := projectionCoeff u v
  let b := projectionCoeff u w
  let c := projectionCoeff s t
  obtain ⟨first,second,ha,hb,hc⟩ := reduced
  have nu : u ≠ 0 := by
    intro h
    have k := congrArg (fun x : V => B.symm x 0) h
    simpa [u,latticeColumn,EuclideanSpace.single_apply] using k
  have ns : s ≠ 0 := by
    intro h
    have k := congrArg (fun x : V => B.symm x 1) h
    simpa [s,projectAway,u,v,latticeColumn,EuclideanSpace.single_apply] using k
  have nl : l ≠ 0 := by
    intro h
    have k := congrArg (fun x : V => B.symm x 2) h
    simpa [l,s,t,projectAway,u,v,w,latticeColumn,EuclideanSpace.single_apply] using k
  have us : inner ℝ u s = 0 := away_orthogonal _ _ nu
  have ut : inner ℝ u t = 0 := away_orthogonal _ _ nu
  have sl : inner ℝ s l = 0 := away_orthogonal _ _ ns
  have ul : inner ℝ u l = 0 := by
    simp only [l,projectAway,inner_sub_right,real_inner_smul_right,us,ut,mul_zero,sub_zero]
  have su : inner ℝ s u = 0 := (real_inner_comm u s).trans us
  have lu : inner ℝ l u = 0 := (real_inner_comm u l).trans ul
  have ls : inner ℝ l s = 0 := (real_inner_comm s l).trans sl
  let d : Axis → V := ![u,s,l]
  have dn (i : Axis) : d i ≠ 0 := by fin_cases i <;> first | exact nu | exact ns | exact nl
  have dd (i j : Axis) (hij : i ≠ j) : inner ℝ (d i) (d j) = 0 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact us | exact ul | exact su | exact sl | exact lu | exact ls
  let vhat (i : Axis) := ‖d i‖⁻¹ • d i
  have on : Orthonormal ℝ vhat := by
    refine ⟨fun i => norm_smul_inv_norm (dn i),?_⟩
    intro i j ne
    simp only [vhat,real_inner_smul_left,real_inner_smul_right,dd i j ne,mul_zero]
  have sp := on.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [V,Axis,finrank_euclideanSpace] : Fintype.card Axis = Module.finrank ℝ V)
  let E : OrthonormalBasis Axis ℝ V := OrthonormalBasis.mk on sp.ge
  have bd (i : Axis) : E i = vhat i := by simp [E]
  have coords (i : Axis) : E.repr (d i) = ‖d i‖ • e i := by
    have h : ‖d i‖ • E i = d i := by
      rw [bd]; dsimp [vhat]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (dn i)),one_smul]
    calc
      _ = E.repr (‖d i‖ • E i) := congrArg E.repr h.symm
      _ = _ := by simp only [map_smul,E.repr_self,e]
  have cu : E.repr u = ‖u‖ • e 0 := coords 0
  have cs : E.repr s = ‖s‖ • e 1 := coords 1
  have cl : E.repr l = ‖l‖ • e 2 := coords 2
  have ev : v = a • u + s := by dsimp [s,a,projectAway]; abel
  have et : t = c • s + l := by dsimp [l,c,projectAway]; abel
  have ew : w = b • u + t := by dsimp [t,b,projectAway]; abel
  have cv : E.repr v = a • (‖u‖ • e 0) + ‖s‖ • e 1 := by rw [ev,map_add,map_smul,cu,cs]
  have ct : E.repr t = c • (‖s‖ • e 1) + ‖l‖ • e 2 := by rw [et,map_add,map_smul,cs,cl]
  have cw : E.repr w = b • (‖u‖ • e 0) + (c • (‖s‖ • e 1) + ‖l‖ • e 2) := by
    rw [ew,map_add,map_smul,cu,ct]
  have row (x : V) :
      E.repr (B x) = x 0 • (‖u‖ • e 0) +
        x 1 • (a • (‖u‖ • e 0) + ‖s‖ • e 1) +
        x 2 • (b • (‖u‖ • e 0) + (c • (‖s‖ • e 1) + ‖l‖ • e 2)) := by
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext i; fin_cases i <;> simp [e,EuclideanSpace.single_apply]
    calc
      _ = E.repr (B (x 0 • e 0 + x 1 • e 1 + x 2 • e 2)) := congrArg (fun y => E.repr (B y)) hx
      _ = _ := by
        simp only [map_add, map_smul]
        change x 0 • E.repr u + x 1 • E.repr v + x 2 • E.repr w = _
        rw [cu, cv, cw]
  let H : ReducedTriangularCoordinates B := {
    orthogonal := E.repr.symm
    r₀ := ‖u‖, r₁ := ‖s‖, r₂ := ‖l‖, a := a, b := b, c := c
    small_a := ha, small_b := hb, small_c := hc
    row₀ := by intro x; change E.repr (B x) 0 = _; rw [row]; simp [e,EuclideanSpace.single_apply] <;> ring
    row₁ := by intro x; change E.repr (B x) 1 = _; rw [row]; simp [e,EuclideanSpace.single_apply] <;> ring
    row₂ := by intro x; change E.repr (B x) 2 = _; rw [row]; simp [e,EuclideanSpace.single_apply] <;> ring }
  have pyth (a : ℝ) (x y : V) (xy : inner ℝ x y = 0) :
      ‖a • x+y‖^2 = (‖x‖*a)^2 + ‖y‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,xy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  refine ⟨H,norm_nonneg _,norm_nonneg _,norm_nonneg _,?_,?_⟩
  · change ‖u‖^2 ≤ (‖u‖*a)^2 + ‖s‖^2
    rw [← pyth _ _ _ us,← ev]
    exact pow_le_pow_left₀ (norm_nonneg _) first 2
  · change ‖s‖^2 ≤ (‖s‖*c)^2 + ‖l‖^2
    rw [← pyth _ _ _ sl,← et]
    exact pow_le_pow_left₀ (norm_nonneg _) second 2

end IsohedralPolycube
