module

public import IsohedralPolycube.RigidCommutator

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open Set Metric Filter
open scoped Topology

private theorem linear_ratio (a b : Rigid) (x : V) :
    rigidLinearOp (a*b⁻¹) (rigidLinearOp b x) = rigidLinearOp a x := by
  have e := rigidLinearOp_mul_apply (a*b⁻¹) b x
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using e.symm

private theorem deviation_ratio (a b : Rigid) :
    rigidDeviation (a*b⁻¹) ≤ ‖rigidLinearOp a - rigidLinearOp b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  obtain ⟨x,rfl⟩ := b.toRealLinearIsometryEquiv.surjective y
  change ‖rigidLinearOp (a*b⁻¹) (rigidLinearOp b x) - rigidLinearOp b x‖ ≤
    ‖rigidLinearOp a-rigidLinearOp b‖ * ‖b.toRealLinearIsometryEquiv x‖
  rw [linear_ratio,LinearIsometryEquiv.norm_map]
  exact (rigidLinearOp a-rigidLinearOp b).le_opNorm x

private theorem normalized_ray {u v : V} {t C δ : ℝ} (hu : ‖u‖ = 1) (ht : 0 ≤ t)
    (hd : 0 < δ) (near : ‖v - t • u‖ ≤ C) (far : 2*C/δ < ‖v‖) :
    v ≠ 0 ∧ ‖‖v‖⁻¹ • v - u‖ < δ := by
  have cpos : 0 ≤ C := (norm_nonneg _).trans near
  have nv : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) far
  have tu : ‖t • u‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hu,mul_one]
  have radial := (abs_norm_sub_norm_le v (t • u)).trans near
  rw [tu, abs_sub_comm] at radial
  have err : ‖v - ‖v‖ • u‖ ≤ 2*C := by
    have eqn : v - ‖v‖ • u = (v-t • u)+(t-‖v‖) • u := by rw [sub_smul]; abel
    have ds : ‖(t-‖v‖) • u‖ = |t-‖v‖| := by rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
    rw [eqn]
    exact (norm_add_le _ _).trans (by rw [ds]; linarith)
  refine ⟨norm_pos_iff.mp nv,?_⟩
  have eqn : ‖v‖⁻¹ • v-u = ‖v‖⁻¹ • (v-‖v‖ • u) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ nv.ne',one_smul]
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr nv.le),
    mul_comm, ← div_eq_mul_inv]
  apply (div_lt_iff₀ nv).2
  linarith [(div_lt_iff₀ hd).1 far]

/-- Arbitrarily far along every prescribed direction, a uniformly dense
Euclidean orbit yields rigid motions with linear part arbitrarily close to
the identity. No discreteness or orientation hypothesis is used. -/
theorem almost_translation_beyond (G : Subgroup Rigid)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (u : V) (hu : ‖u‖ = 1) (ε δ T : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ g ∈ G, T < ‖g 0‖ ∧ g 0 ≠ 0 ∧ rigidDeviation g < ε ∧
      ‖‖g 0‖⁻¹ • g 0 - u‖ < δ := by
  classical
  obtain ⟨R,hR⟩ := dense
  have reach (n : ℕ) : ∃ g : G, dist ((n:ℝ) • u) (g.val 0) ≤ R := by
    obtain ⟨g,hg,close⟩ := hR ((n:ℝ) • u)
    exact ⟨⟨g,hg⟩,close⟩
  choose p hp using reach
  let A (n : ℕ) := rigidLinearOp (p n).val
  have bounded (n) : A n ∈ closedBall (0 : V →L[ℝ] V) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact ((p n).val.toRealLinearIsometryEquiv.norm_toContinuousLinearMap).le
  obtain ⟨L,_,φ,strict,conv⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall bounded
  obtain ⟨N,close⟩ := Metric.tendsto_atTop.1 conv (ε/2) (by linarith)
  let b := (p (φ N)).val
  let C := ‖b 0‖ + R
  obtain ⟨K,hK⟩ := exists_nat_gt (C + max T (2*C/δ))
  let k := max N K
  let n := φ k
  let a := (p n).val
  let g := a*b⁻¹
  have large : C + max T (2*C/δ) < (n:ℝ) := by
    have h : K ≤ n := (le_max_right N K).trans (strict.id_le k)
    exact hK.trans_le (by exact_mod_cast h)
  have dev : rigidDeviation g < ε := by
    have first := close k (le_max_left N K)
    have second := close N le_rfl
    change dist (A n) L < ε/2 at first
    change dist (A (φ N)) L < ε/2 at second
    have tri := dist_triangle_right (A n) (A (φ N)) L
    have sep : dist (A n) (A (φ N)) < ε := by linarith
    exact (deviation_ratio a b).trans_lt (by simpa only [dist_eq_norm] using sep)
  have shift : dist (g 0) (a 0) = ‖b 0‖ := by
    change dist (a (b.symm 0)) (a 0) = ‖b 0‖
    rw [a.dist_eq, ← b.dist_eq (b.symm 0) 0, b.apply_symm_apply, dist_zero_left]
  have near : ‖g 0 - (n:ℝ) • u‖ ≤ C := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (g 0) (a 0) + dist (a 0) ((n:ℝ) • u) := dist_triangle _ _ _
      _ ≤ C := by rw [shift, dist_comm (a 0)]; exact add_le_add_right (hp n) _
  have lower : (n:ℝ) - ‖g 0‖ ≤ C := by
    have e := norm_sub_norm_le ((n:ℝ) • u) (g 0)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),hu,mul_one,norm_sub_rev] at e
    exact e.trans near
  have dlarge : 2*C/δ < ‖g 0‖ := by linarith [le_max_right T (2*C/δ)]
  obtain ⟨nonzero,direction⟩ := normalized_ray hu (Nat.cast_nonneg n) hd near dlarge
  exact ⟨g,G.mul_mem (p n).property (G.inv_mem (p (φ N)).property),
    by linarith [le_max_left T (2*C/δ)], nonzero, dev, direction⟩

theorem almost_translation_in_cone (G : Subgroup Rigid)
    (dense : ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist x (g 0) ≤ R)
    (u : V) (hu : ‖u‖ = 1) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ g ∈ G, g 0 ≠ 0 ∧ rigidDeviation g < ε ∧ ‖‖g 0‖⁻¹ • g 0-u‖ < δ := by
  obtain ⟨g,hg,_,nz,dev,dir⟩ := almost_translation_beyond G dense u hu ε δ 0 he hd
  exact ⟨g,hg,nz,dev,dir⟩

/-- A uniform operator-norm gap at the identity makes the whole point group
finite. Two rotations in the same net ball have quotient in the gap. -/
theorem finite_linear_range_of_deviation_gap (G : Subgroup Rigid)
    (gap : ∀ g ∈ G, rigidDeviation g < 1/2 → rigidDeviation g = 0) :
    (Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)).Finite := by
  classical
  let Ω := Set.range (fun g : G => g.val.toRealLinearIsometryEquiv)
  let op (u : Ω) := u.val.toContinuousLinearEquiv.toContinuousLinearMap
  have bounded (u : Ω) : op u ∈ closedBall (0 : V →L[ℝ] V) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact u.val.norm_toContinuousLinearMap.le
  obtain ⟨net,hfin,hnet⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : V →L[ℝ] V) 1).totallyBounded (1/4) (by norm_num)
  have cover (u : Ω) : ∃ a : net, dist (op u) a.val < 1/4 := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hnet (bounded u))
    obtain ⟨mem,close⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,mem⟩,close⟩
  choose center close using cover
  letI : Finite net := hfin.to_subtype
  change Finite Ω
  apply Finite.of_injective center
  intro u v same
  obtain ⟨a,ha⟩ := u.property
  obtain ⟨b,hb⟩ := v.property
  have hu := close u
  have hv := close v
  rw [same] at hu
  have triangle := dist_triangle_right (op u) (op v) (center v).val
  have d : dist (op u) (op v) < 1/2 := by linarith
  have ops : ‖rigidLinearOp a.val-rigidLinearOp b.val‖ < 1/2 := by
    change dist u.val.toContinuousLinearEquiv.toContinuousLinearMap
      v.val.toContinuousLinearEquiv.toContinuousLinearMap < _ at d
    rw [← ha,← hb,dist_eq_norm] at d
    exact d
  let q := a.val*b.val⁻¹
  have zero := gap q (G.mul_mem a.property (G.inv_mem b.property))
    ((deviation_ratio a.val b.val).trans_lt ops)
  have opid : rigidLinearOp q = ContinuousLinearMap.id ℝ V :=
    sub_eq_zero.mp (norm_eq_zero.mp zero)
  apply Subtype.ext
  rw [← ha,← hb]
  apply LinearIsometryEquiv.ext
  intro x
  have h := linear_ratio a.val b.val x
  change rigidLinearOp q (rigidLinearOp b.val x) = rigidLinearOp a.val x at h
  rw [opid] at h
  exact h.symm

end IsohedralPolycube
