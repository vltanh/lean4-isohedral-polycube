module

public import IsohedralPolycube.AlmostTranslations
public import IsohedralPolycube.RotationScale

@[expose] public section
noncomputable section

namespace IsohedralPolycube

private theorem least_displacement (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (p : Rigid → Prop) (existsGood : ∃ g ∈ G, p g) :
    ∃ a ∈ G, p a ∧ ∀ g ∈ G, p g → ‖a 0‖ ≤ ‖g 0‖ := by
  classical
  obtain ⟨w,hw,pw⟩ := existsGood
  let S := {g : Rigid | (g ∈ G ∧ ‖g 0‖ ≤ ‖w 0‖) ∧ p g}
  letI : Finite S := ((proper ‖w 0‖).subset (fun _ h => h.1 : S ⊆ _)).to_subtype
  let w' : S := ⟨w,⟨hw,le_rfl⟩,pw⟩
  letI : Nonempty S := ⟨w'⟩
  obtain ⟨a,min⟩ := Finite.exists_min (fun s : S => ‖s.val 0‖)
  refine ⟨a,a.property.1.1,a.property.2,?_⟩
  intro g hg pg
  by_cases h : ‖g 0‖ ≤ ‖w 0‖
  · exact min ⟨g,⟨hg,h⟩,pg⟩
  · exact (min w').trans (le_of_not_ge h)

private theorem cone_witness (G : Subgroup Rigid)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (D : V →L[ℝ] V) (small : ‖D‖ < 1/2) (t : ℝ) (tp : 0 < t)
    (u : V) (un : ‖u‖ = 1) (du : ‖D u‖ = t) :
    ∃ b ∈ G, rigidDeviation b < t^2/32 ∧ (t/2)*‖b 0‖ < ‖D (b 0)‖ := by
  obtain ⟨b,hb,nz,dev,dir⟩ := almost_translation_in_cone G dense u un (t^2/32) t
    (by positivity) tp
  let v := ‖b 0‖⁻¹ • b 0
  have bn := norm_pos_iff.mpr nz
  have err : ‖D (v-u)‖ < t/2 := calc
    _ ≤ ‖D‖*‖v-u‖ := D.le_opNorm _
    _ ≤ (1/2)*‖v-u‖ := mul_le_mul_of_nonneg_right small.le (norm_nonneg _)
    _ < t/2 := by change ‖v-u‖ < t at dir; linarith
  have dist := norm_sub_norm_le (D u) (D v)
  rw [du,norm_sub_rev (D u) (D v),← map_sub] at dist
  have scale : ‖D v‖ = ‖b 0‖⁻¹*‖D (b 0)‖ := by
    simp only [v,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bn)]
  have gt : t/2 < ‖D (b 0)‖/‖b 0‖ := by
    rw [scale] at dist
    calc
      _ < ‖b 0‖⁻¹ * ‖D (b 0)‖ := by linarith
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  exact ⟨b,hb,dev,(lt_div_iff₀ bn).mp gt⟩

/-- A small rotation in a discrete cocompact three-dimensional isometry
group is the identity. We minimize the displacement of a counterexample
and then of a group element in an open cone, as in Buser's Lemma B.
On the image of a three-dimensional rotation difference the scale is
constant, which gives the cone estimate directly. -/
theorem small_deviation_vanishes (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) :
    ∀ g ∈ G, rigidDeviation g < 1/2 → rigidDeviation g = 0 := by
  intro g hg hs
  by_contra nonzero
  let bad (a : Rigid) := 0 < rigidDeviation a ∧ rigidDeviation a < 1/2
  have badg : bad g := ⟨lt_of_le_of_ne (rigidDeviation_nonneg g) (Ne.symm nonzero), hs⟩
  obtain ⟨a,ha,⟨ap,small⟩,amin⟩ := least_displacement G proper bad ⟨g,hg,badg⟩
  let D := rigidLinearOp a - ContinuousLinearMap.id ℝ V
  obtain ⟨t,tp,ts,twice,u,un,du⟩ := small_rotation_scale a ap small
  change ∀ x : V, ‖D (D x)‖ = t*‖D x‖ at twice
  have tl : t < 1/2 := ts.trans_lt small
  let good (b : Rigid) := rigidDeviation b < t^2/32 ∧ (t/2)*‖b 0‖ < ‖D (b 0)‖
  obtain ⟨b,hb,⟨close,cone⟩,bmin⟩ := least_displacement G proper good
    (cone_witness G dense D small t tp u un du)
  have bn : 0 < ‖b 0‖ := by
    apply norm_pos_iff.mpr
    intro eq
    rw [eq,map_zero,norm_zero,mul_zero] at cone
    exact lt_irrefl _ cone
  have dn : 0 < ‖D (b 0)‖ := (mul_pos (by linarith) bn).trans cone
  let c := rigidCommutator a b
  have hc : c ∈ G := G.mul_mem (G.mul_mem (G.mul_mem ha hb) (G.inv_mem ha)) (G.inv_mem hb)
  have dc : rigidDeviation c ≤ rigidDeviation b := calc
    _ ≤ 2*rigidDeviation a*rigidDeviation b := rigidCommutator_deviation_le a b
    _ ≤ _ := by
      have ha' : 2 * rigidDeviation a ≤ 1 := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' (rigidDeviation_nonneg b)
  let r := c 0 - D (b 0)
  have split : c 0 = D (b 0) + r := by dsimp [r]; abel
  have err : ‖r‖ < (t/8)*‖D (b 0)‖ := by
    by_cases z : rigidDeviation b = 0
    · have eq : c 0 = D (b 0) := rigidCommutator_error_zero a b z
      have hr : r = 0 := by change c 0-D (b 0) = 0; rw [eq,sub_self]
      rw [hr,norm_zero]
      exact mul_pos (by positivity) dn
    · have ab : ‖a 0‖ ≤ ‖b 0‖ := by
        apply amin b hb
        refine ⟨lt_of_le_of_ne (rigidDeviation_nonneg b) (Ne.symm z), ?_⟩
        have ht : 0 ≤ 1 - t := by linarith
        nlinarith [mul_nonneg ht tp.le]
      have e := rigidCommutator_error_le a b
      change ‖r‖ ≤ rigidDeviation b*‖a 0‖ + rigidDeviation c*‖b 0‖ at e
      have charge : ‖r‖ ≤ 2*rigidDeviation b*‖b 0‖ := by
        linarith [mul_le_mul_of_nonneg_left ab (rigidDeviation_nonneg b),
          mul_le_mul_of_nonneg_right dc bn.le]
      have budget := mul_lt_mul_of_pos_right close bn
      have room := mul_lt_mul_of_pos_left cone (show 0 < t/8 by positivity)
      nlinarith only [charge,budget,room]
  have shorter : ‖c 0‖ < ‖b 0‖ := by
    have db := D.le_opNorm (b 0)
    change ‖D (b 0)‖ ≤ rigidDeviation a * ‖b 0‖ at db
    have e := mul_lt_mul_of_pos_right (show t/8 < 1 by linarith) dn
    have sum := norm_add_le (D (b 0)) r
    rw [← split] at sum
    nlinarith only [sum,err,e,db,mul_lt_mul_of_pos_right small bn]
  have cone' : (t/2)*‖c 0‖ < ‖D (c 0)‖ := by
    have sum := norm_add_le (D (b 0)) r
    rw [← split] at sum
    have lower := norm_sub_norm_le (D (D (b 0))) (D (c 0))
    have diff : D (D (b 0)) - D (c 0) = -(D r) := by
      rw [split,map_add]; abel
    rw [diff,norm_neg,twice] at lower
    have dr := D.le_opNorm r
    change ‖D r‖ ≤ rigidDeviation a * ‖r‖ at dr
    have e := mul_le_mul_of_nonneg_right (show rigidDeviation a + t/2 ≤ 1 by linarith)
      (norm_nonneg r)
    have sc := mul_le_mul_of_nonneg_left sum (show 0 ≤ t/2 by linarith)
    have slack := mul_pos tp dn
    nlinarith only [sc,lower,dr,e,err,slack]
  exact (not_lt_of_ge (bmin c hc ⟨dc.trans_lt close,cone'⟩)) shorter

/-- The linear parts of a discrete, cocompact Euclidean group form a finite
group in dimension three. -/
theorem crystallographic_linear_parts_finite (G : Subgroup Rigid)
    (proper : ∀ R : ℝ, {g : Rigid | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R) :
    (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite :=
  finite_linear_range_of_deviation_gap G (small_deviation_vanishes G proper dense)

end IsohedralPolycube
