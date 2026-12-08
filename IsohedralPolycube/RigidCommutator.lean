module

public import IsohedralPolycube.Geometry

@[expose] public section
noncomputable section

namespace IsohedralPolycube

/-- The linear term of an affine isometry, as a bounded real operator. -/
def rigidLinearOp (g : Rigid) : V →L[ℝ] V :=
  g.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Buser's operator norm measuring the departure of the linear part from the identity. -/
def rigidDeviation (g : Rigid) : ℝ :=
  ‖rigidLinearOp g - ContinuousLinearMap.id ℝ V‖

def rigidCommutator (a b : Rigid) : Rigid := a*b*a⁻¹*b⁻¹

theorem rigidLinearOp_apply (g : Rigid) (x : V) : rigidLinearOp g x = g x - g 0 :=
  g.toRealLinearIsometryEquiv_apply x

theorem rigid_apply_affine (g : Rigid) (x : V) : g x = rigidLinearOp g x + g 0 := by
  rw [rigidLinearOp_apply,sub_add_cancel]

theorem rigidLinearOp_norm (g : Rigid) (x : V) : ‖rigidLinearOp g x‖ = ‖x‖ :=
  g.toRealLinearIsometryEquiv.norm_map x

theorem rigidLinearOp_mul_apply (a b : Rigid) (x : V) :
    rigidLinearOp (a*b) x = rigidLinearOp a (rigidLinearOp b x) := by
  rw [rigidLinearOp_apply (a*b),rigidLinearOp_apply b,map_sub,
    rigidLinearOp_apply a,rigidLinearOp_apply a]
  change a (b x)-a (b 0) = (a (b x)-a 0)-(a (b 0)-a 0)
  abel

theorem rigidDeviation_nonneg (g : Rigid) : 0 ≤ rigidDeviation g := norm_nonneg _

theorem rigidDeviation_apply_le (g : Rigid) (x : V) :
    ‖rigidLinearOp g x - x‖ ≤ rigidDeviation g * ‖x‖ :=
  (rigidLinearOp g - ContinuousLinearMap.id ℝ V).le_opNorm x

theorem rigidDeviation_eq_zero_iff (g : Rigid) :
    rigidDeviation g = 0 ↔ rigidLinearOp g = ContinuousLinearMap.id ℝ V := by
  rw [rigidDeviation,norm_eq_zero,sub_eq_zero]

private theorem commutator_reorder (a b : Rigid) :
    rigidCommutator a b * (b*a) = a*b := by
  unfold rigidCommutator
  group

private theorem commute_linear (a b : Rigid) (y : V) :
    rigidLinearOp (rigidCommutator a b) (rigidLinearOp b (rigidLinearOp a y)) =
      rigidLinearOp a (rigidLinearOp b y) := by
  have e := congrArg (fun g => rigidLinearOp g y) (commutator_reorder a b)
  simpa only [rigidLinearOp_mul_apply] using e

/-- The linear deviation of the commutator is second order in the two deviations. -/
theorem rigidCommutator_deviation_le (a b : Rigid) :
    rigidDeviation (rigidCommutator a b) ≤ 2 * rigidDeviation a * rigidDeviation b := by
  let c := rigidCommutator a b
  have ma := rigidDeviation_nonneg a
  have mb := rigidDeviation_nonneg b
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num) ma) mb)
  intro x
  obtain ⟨v,hv⟩ := b.toRealLinearIsometryEquiv.surjective x
  obtain ⟨y,hy⟩ := a.toRealLinearIsometryEquiv.surjective v
  change rigidLinearOp a y = v at hy
  change rigidLinearOp b v = x at hv
  rw [← hv,← hy]
  change ‖rigidLinearOp c (rigidLinearOp b (rigidLinearOp a y)) -
    rigidLinearOp b (rigidLinearOp a y)‖ ≤ _
  rw [commute_linear,rigidLinearOp_norm,rigidLinearOp_norm]
  let u := rigidLinearOp b y-y
  let w := rigidLinearOp a y-y
  have diff : rigidLinearOp a (rigidLinearOp b y) - rigidLinearOp b (rigidLinearOp a y) =
      (rigidLinearOp a u-u) - (rigidLinearOp b w-w) := by
    dsimp [u,w]
    rw [map_sub,map_sub]
    abel
  rw [diff]
  calc
    _ ≤ ‖rigidLinearOp a u-u‖ + ‖rigidLinearOp b w-w‖ := norm_sub_le _ _
    _ ≤ rigidDeviation a * ‖u‖ + rigidDeviation b * ‖w‖ :=
      add_le_add (rigidDeviation_apply_le a u) (rigidDeviation_apply_le b w)
    _ ≤ rigidDeviation a*(rigidDeviation b*‖y‖) + rigidDeviation b*(rigidDeviation a*‖y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (rigidDeviation_apply_le b y) ma)
        (mul_le_mul_of_nonneg_left (rigidDeviation_apply_le a y) mb)
    _ = _ := by ring

/-- The translation of the commutator differs from the action of the first
linear deviation on the second translation by two controlled terms. -/
theorem rigidCommutator_error_le (a b : Rigid) :
    ‖rigidCommutator a b 0 - (rigidLinearOp a (b 0) - b 0)‖ ≤
      rigidDeviation b * ‖a 0‖ + rigidDeviation (rigidCommutator a b) * ‖b 0‖ := by
  let c := rigidCommutator a b
  obtain ⟨y,hy⟩ := a.toRealLinearIsometryEquiv.surjective (a 0)
  change rigidLinearOp a y = a 0 at hy
  have balance := congrArg (fun g : Rigid => g 0) (commutator_reorder a b)
  change c (b (a 0)) = a (b 0) at balance
  rw [rigid_apply_affine c (b (a 0)),rigid_apply_affine b (a 0),map_add,
    rigid_apply_affine a (b 0)] at balance
  have off : c 0 = (rigidLinearOp a (b 0)+a 0) -
      (rigidLinearOp c (rigidLinearOp b (a 0))+rigidLinearOp c (b 0)) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm (c 0)]
    exact balance
  have error : c 0 - (rigidLinearOp a (b 0) - b 0) =
      rigidLinearOp a (y - rigidLinearOp b y) + (b 0 - rigidLinearOp c (b 0)) := by
    rw [off,map_sub,← commute_linear a b y,hy]
    abel
  have yn : ‖y‖ = ‖a 0‖ := (rigidLinearOp_norm a y).symm.trans (congrArg norm hy)
  change ‖c 0 - (rigidLinearOp a (b 0) - b 0)‖ ≤ _
  rw [error]
  calc
    _ ≤ ‖rigidLinearOp a (y - rigidLinearOp b y)‖ + ‖b 0 - rigidLinearOp c (b 0)‖ :=
      norm_add_le _ _
    _ = ‖rigidLinearOp b y-y‖ + ‖rigidLinearOp c (b 0)-b 0‖ := by
      rw [rigidLinearOp_norm,norm_sub_rev y,norm_sub_rev (b 0)]
    _ ≤ rigidDeviation b * ‖y‖ + rigidDeviation c * ‖b 0‖ :=
      add_le_add (rigidDeviation_apply_le b y) (rigidDeviation_apply_le c (b 0))
    _ = _ := by rw [yn]

theorem rigidCommutator_error_le_sum (a b : Rigid) :
    ‖rigidCommutator a b 0 - (rigidLinearOp a (b 0) - b 0)‖ ≤
      (rigidDeviation b + rigidDeviation (rigidCommutator a b)) * ‖a 0‖ +
        rigidDeviation (rigidCommutator a b) * ‖b 0‖ := by
  apply (rigidCommutator_error_le a b).trans
  rw [add_mul]
  linarith [mul_nonneg (rigidDeviation_nonneg (rigidCommutator a b)) (norm_nonneg (a 0))]

theorem rigidCommutator_error_zero (a b : Rigid) (hb : rigidDeviation b = 0) :
    rigidCommutator a b 0 = rigidLinearOp a (b 0) - b 0 := by
  have bound := rigidCommutator_deviation_le a b
  rw [hb,mul_zero] at bound
  have hc := le_antisymm bound (rigidDeviation_nonneg _)
  have e := rigidCommutator_error_le a b
  rw [hc,hb,zero_mul,zero_mul,zero_add] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

theorem rigidCommutator_error_zero_of_linear_id (a b : Rigid)
    (hb : rigidLinearOp b = ContinuousLinearMap.id ℝ V) :
    rigidCommutator a b 0 = rigidLinearOp a (b 0) - b 0 :=
  rigidCommutator_error_zero a b ((rigidDeviation_eq_zero_iff b).mpr hb)

end IsohedralPolycube
