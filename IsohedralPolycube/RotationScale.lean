module

public import IsohedralPolycube.RigidCommutator
public import IsohedralPolycube.PointGroupOrder
public import IsohedralPolycube.MatrixEncoding
public import IsohedralPolycube.MatrixDecoding

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open Search
open scoped Matrix

private abbrev Mat3 := Matrix Axis Axis ℝ

/-- For a proper rotation the square of the norm of its displacement on the
image plane is the scalar 3 minus the trace. The identity is also valid for
the identity rotation, when the image plane degenerates. -/
private theorem rotation_gram (A : Mat3) (orth : A.transpose * A = 1)
    (det : A.det = 1) :
    ((A-1).transpose * (A-1)) * (A-1) = (3-A.trace) • (A-1) := by
  have opp : A*A.transpose = 1 := mul_eq_one_comm.mp orth
  have adj : A.adjugate = A.transpose := by
    calc
      _ = A.adjugate * (A*A.transpose) := by rw [opp,mul_one]
      _ = (A.det • (1:Mat3)) * A.transpose := by rw [← mul_assoc,Matrix.adjugate_mul]
      _ = _ := by simp [det]
  have quad : A*A = A.trace • A - A.adjugate.trace • (1:Mat3) + A.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_three,Matrix.adjugate_fin_three,Matrix.one_apply,
        Matrix.mul_apply,Axis,Fin.sum_univ_succ] <;> ring
  rw [adj,Matrix.trace_transpose] at quad
  have relation : (A + A.transpose) * (A-1) = (A.trace-1) • (A-1) := by
    rw [add_mul,mul_sub,mul_sub,mul_one,mul_one,orth,quad]
    module
  have gram : (A-1).transpose * (A-1) = (2:ℝ) • (1:Mat3) - (A+A.transpose) := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,orth,mul_one,one_mul]
    module
  rw [gram,sub_mul,smul_mul_assoc,one_mul,relation]
  module

private theorem gram_norm (D : Mat3) (t : ℝ)
    (h : (D.transpose*D)*D = t • D) (x : V) :
    ‖matPoint D (matPoint D x)‖^2 = t*‖matPoint D x‖^2 := by
  have sm (y : V) : matPoint (t • D) y = t • matPoint D y := by
    ext i
    change _ = t * (matPoint D y) i
    simp [matPoint] <;> ring
  rw [← selfProd,transposeDot,mat_compose D.transpose D,mat_compose,h,sm,← selfProd]
  simp [scalarProd] <;> ring

/-- Every small nonidentity orthogonal displacement in three dimensions acts
with a single positive scale on its image. A normalized vector in that
image attains the scale. -/
theorem small_rotation_scale (g : Rigid) (positive : 0 < rigidDeviation g)
    (small : rigidDeviation g < 1/2) :
    let D := rigidLinearOp g - ContinuousLinearMap.id ℝ V
    ∃ t : ℝ, 0 < t ∧ t ≤ rigidDeviation g ∧ (∀ x : V, ‖D (D x)‖ = t*‖D x‖) ∧
      ∃ u : V, ‖u‖ = 1 ∧ ‖D u‖ = t := by
  classical
  let Q := g.toRealLinearIsometryEquiv
  let D := rigidLinearOp g - ContinuousLinearMap.id ℝ V
  let A := entries Q.toLinearEquiv.toLinearMap
  have orth : A.transpose*A = 1 := by
    change (entries Q.toLinearEquiv.toLinearMap).transpose * entries Q.toLinearEquiv.toLinearMap = 1
    simp only [entries_toMatrix]
    have hu := Matrix.mem_unitaryGroup_iff'.mp (Q.toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun Axis ℝ) (EuclideanSpace.basisFun Axis ℝ))
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have repr (x : V) : matPoint (A - (1 : Mat3)) x = D x := by
    have sub : matPoint (A - (1 : Mat3)) x = matPoint A x - matPoint (1 : Mat3) x := by
      ext i
      change _ = (matPoint A x) i - (matPoint (1:Mat3) x) i
      simp [matPoint, Matrix.sub_apply] <;> ring
    rw [sub,mat_identity,entries_act] <;> rfl
  have upper := (orth_trace A orth).1
  have diag (i : Axis) : 1/2 < A i i := by
    have e : ‖D (unit i)‖ ≤ rigidDeviation g := by
      simpa [unit,EuclideanSpace.norm_single,rigidDeviation,D] using D.le_opNorm (unit i)
    have b : |(D (unit i)) i| ≤ ‖D (unit i)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (D (unit i)) i
    have id : (D (unit i)) i = A i i - 1 := by
      change A i i - (unit i) i = A i i - 1
      simp [unit,EuclideanSpace.single_apply]
    rw [id] at b
    linarith [(abs_le.mp b).1]
  have det : A.det = 1 := by
    have e := congrArg Matrix.det orth
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at e
    rcases mul_self_eq_one_iff.mp e with h|h
    · exact h
    · have negOrth : (-A).transpose*(-A) = 1 := by simpa using orth
      have negDet : (-A).det = 1 := by norm_num [Matrix.det_neg,Axis,h]
      have lo := special_trace_lower (-A) negOrth negDet
      rw [Matrix.trace_neg,Matrix.trace_fin_three] at lo
      linarith [diag 0,diag 1,diag 2]
  have witness : ∃ x : V, D x ≠ 0 := by
    by_contra! h
    have eq : D = 0 := ContinuousLinearMap.ext h
    change 0 < ‖D‖ at positive
    simpa [eq] using positive
  obtain ⟨x,hx⟩ := witness
  have strict : A.trace < 3 := by
    apply lt_of_le_of_ne upper
    intro e
    have eq := (orth_trace A orth).2 e
    apply hx
    rw [← repr,eq,sub_self]
    ext i
    simp [matPoint]
  let t := Real.sqrt (3-A.trace)
  have tp : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ts : t^2 = 3-A.trace := Real.sq_sqrt (by linarith)
  have twice (v : V) : ‖D (D v)‖ = t*‖D v‖ := by
    have h := gram_norm (A - (1 : Mat3)) _ (rotation_gram A orth det) v
    simp only [repr] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg tp.le (norm_nonneg _))).mp
    rw [mul_pow,ts,h]
  let u : V := ‖D x‖⁻¹ • D x
  have xp : 0 < ‖D x‖ := norm_pos_iff.mpr hx
  have un : ‖u‖ = 1 := norm_smul_inv_norm hx
  have du : ‖D u‖ = t := by
    simp only [u,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),twice]
    field_simp [xp.ne'] <;> ring
  refine ⟨t,tp,?_,twice,u,un,du⟩
  have bound := D.le_opNorm u
  rw [du,un,mul_one] at bound
  exact bound

end IsohedralPolycube
