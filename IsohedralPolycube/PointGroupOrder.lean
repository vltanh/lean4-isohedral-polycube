module

public import IsohedralPolycube.Geometry
public import Mathlib.RepresentationTheory.Character

@[expose] public section
noncomputable section

namespace IsohedralPolycube
open scoped Matrix TensorProduct
open Matrix

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- An orthogonal matrix attains trace three only at the identity. -/
theorem orth_trace (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.transpose * A = 1) :
    A.trace ≤ 3 ∧ (A.trace = 3 → A = 1) := by
  have col (j : Fin 3) : (A 0 j)^2 + (A 1 j)^2 + (A 2 j)^2 = 1 := by
    have e := congrArg (fun X : M3 => X j j) h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, pow_two,
      Matrix.one_apply, add_assoc] using e
  have cap (i j : Fin 3) : A i j ≤ 1 := by
    by_contra! bad
    have big : 1 < (A i j)^2 := by nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < A i j+1 by linarith)]
    fin_cases i
    · change 1 < (A 0 j)^2 at big
      nlinarith only [col j, big, sq_nonneg (A 1 j), sq_nonneg (A 2 j)]
    · change 1 < (A 1 j)^2 at big
      nlinarith only [col j, big, sq_nonneg (A 0 j), sq_nonneg (A 2 j)]
    · change 1 < (A 2 j)^2 at big
      nlinarith only [col j, big, sq_nonneg (A 0 j), sq_nonneg (A 1 j)]
  simp only [Matrix.trace_fin_three]
  constructor
  · linarith [cap 0 0,cap 1 1,cap 2 2]
  · intro eqTrace
    have diag (i : Fin 3) : A i i = 1 := by
      fin_cases i
      · change A 0 0 = 1
        linarith only [eqTrace, cap 0 0, cap 1 1, cap 2 2]
      · change A 1 1 = 1
        linarith only [eqTrace, cap 0 0, cap 1 1, cap 2 2]
      · change A 2 2 = 1
        linarith only [eqTrace, cap 0 0, cap 1 1, cap 2 2]
    have residual (j : Fin 3) : (∑ i, (A i j - (1:M3) i j)^2) = 0 := by
      rw [Fin.sum_univ_three]
      have h₀ := col 0; have h₁ := col 1; have h₂ := col 2
      fin_cases j <;> norm_num [Matrix.one_apply,diag] at h₀ h₁ h₂ ⊢ <;> nlinarith
    ext i j
    have le := Finset.single_le_sum (f := fun k : Fin 3 => (A k j - (1:M3) k j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [residual j] at le
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm le (sq_nonneg _)))

private theorem second_trace (A : M3) (orth : A.transpose*A = 1) (det : A.det = 1) :
    (A*A).trace + 2*A.trace = A.trace^2 := by
  have opposite : A*A.transpose = 1 := mul_eq_one_comm.mp orth
  have adj : A.adjugate = A.transpose := by
    calc
      _ = A.adjugate * (A * A.transpose) := by rw [opposite,mul_one]
      _ = (A.det • (1:M3)) * A.transpose := by rw [← mul_assoc,Matrix.adjugate_mul]
      _ = _ := by simp [det]
  have expand : (A*A).trace + 2*A.adjugate.trace = A.trace^2 := by
    simp [Matrix.trace_fin_three, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring
  simpa only [adj, Matrix.trace_transpose] using expand

theorem special_trace_lower (A : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : A.transpose * A = 1) (det : A.det = 1) :
    -1 ≤ A.trace := by
  have sqorth : (A*A).transpose*(A*A) = 1 := by
    rw [Matrix.transpose_mul]
    calc
      (A.transpose*A.transpose)*(A*A) = A.transpose*(A.transpose*A)*A := by simp [mul_assoc]
      _ = 1 := by rw [orth,mul_one,orth]
  have limit := (orth_trace _ sqorth).1
  have e := second_trace A orth det
  by_contra! bad
  nlinarith [mul_pos (show 0 < -1-A.trace by linarith) (show 0 < 3-A.trace by linarith)]

private theorem character_sum {G E : Type*} [Group G] [Fintype G] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (ρ : Representation ℝ G E) :
    ∃ a : ℤ, (∑ g : G, ρ.character g) = (Nat.card G : ℝ)*a := by
  have nonzero : (Nat.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  letI := invertibleOfNonzero nonzero
  refine ⟨(Module.finrank ℝ ρ.invariants : ℤ),?_⟩
  have av := ρ.card_inv_mul_sum_char_eq_finrank
  push_cast
  calc
    _ = (Nat.card G : ℝ) * ((Nat.card G : ℝ)⁻¹ * ∑ g : G, ρ.character g) := by
      rw [← mul_assoc,mul_inv_cancel₀ nonzero,one_mul]
    _ = _ := by rw [av]

/-- For a faithful orientation-preserving group with integral traces, the
only nonidentity trace values are -1, 0, 1 and 2. A degree-four polynomial
vanishing on these four values has value 24 at the identity. Tensor powers
show that its average over the group is an integer. -/
theorem rotation_order_dvd_24 {G : Type*} [Group G] [Finite G]
    (σ : G →* Matrix (Fin 3) (Fin 3) ℝ) (faithful : Function.Injective σ)
    (orth : ∀ g, (σ g).transpose * σ g = 1) (det : ∀ g, (σ g).det = 1)
    (integral : ∀ g, ∃ t : ℤ, (σ g).trace = (t:ℝ)) : Nat.card G ∣ 24 := by
  classical
  letI := Fintype.ofFinite G
  let ρ : Representation ℝ G (Fin 3 → ℝ) :=
    (Matrix.toLinAlgEquiv' : M3 ≃ₐ[ℝ] Module.End ℝ (Fin 3 → ℝ)).toRingEquiv.toMonoidHom.comp σ
  have trace (g : G) : ρ.character g = (σ g).trace := by
    change LinearMap.trace ℝ _ (σ g).toLin' = _
    exact Matrix.trace_toLin'_eq _
  let χ := ρ.character
  let χ₂ := Representation.tprod ρ ρ
  let χ₃ := Representation.tprod χ₂ ρ
  let χ₄ := Representation.tprod χ₂ χ₂
  let E := Fin 3 → ℝ
  let E₂ := E ⊗[ℝ] E
  let E₃ := E₂ ⊗[ℝ] E
  let E₄ := E₂ ⊗[ℝ] E₂
  have c₂ (g : G) : χ₂.character g = (χ g)^2 := by
    simp [χ₂,χ,Representation.char_tensor,pow_two]
  have c₃ (g : G) : Representation.character (V := E₃) χ₃ g = (χ g)^3 := by
    change Representation.character (V := (E ⊗[ℝ] E) ⊗[ℝ] E)
      (Representation.tprod (Representation.tprod ρ ρ) ρ) g = _
    simp only [Representation.char_tensor, Pi.mul_apply, χ]
    ring
  have c₄ (g : G) : Representation.character (V := E₄) χ₄ g = (χ g)^4 := by
    change Representation.character (V := (E ⊗[ℝ] E) ⊗[ℝ] (E ⊗[ℝ] E))
      (Representation.tprod (Representation.tprod ρ ρ) (Representation.tprod ρ ρ)) g = _
    simp only [Representation.char_tensor, Pi.mul_apply, χ]
    ring
  obtain ⟨a₁,h₁⟩ := character_sum ρ
  obtain ⟨a₂,h₂⟩ := character_sum χ₂
  obtain ⟨a₃,h₃⟩ := character_sum (E := E₃) χ₃
  obtain ⟨a₄,h₄⟩ := character_sum (E := E₄) χ₄
  change (∑ g, χ g) = _ at h₁
  simp_rw [c₂] at h₂
  simp_rw [c₃] at h₃
  simp_rw [c₄] at h₄
  let P (x : ℝ) := (x+1)*x*(x-1)*(x-2)
  have pointwise (g : G) : P (χ g) = if g = 1 then 24 else 0 := by
    change P (ρ.character g) = _
    rw [trace]
    by_cases hg : g = 1
    · subst g
      norm_num [P,Matrix.trace_fin_three,Matrix.one_apply]
    · rw [if_neg hg]
      obtain ⟨t,ht⟩ := integral g
      have lower := special_trace_lower _ (orth g) (det g)
      have upper := (orth_trace _ (orth g)).1
      have neq : (σ g).trace ≠ 3 := by
        intro h
        exact hg (faithful (((orth_trace _ (orth g)).2 h).trans (map_one σ).symm))
      rw [ht] at lower upper neq ⊢
      have lo : -1 ≤ t := by exact_mod_cast lower
      have hi : t ≤ 3 := by exact_mod_cast upper
      have ne : t ≠ 3 := by exact_mod_cast neq
      interval_cases t <;> first | contradiction | norm_num [P]
  have total : (∑ g : G, P (χ g)) = 24 := by simp_rw [pointwise] <;> simp
  have expand (g : G) : P (χ g) = (χ g)^4 - 2*(χ g)^3 - (χ g)^2 + 2*χ g := by
    unfold P
    ring
  simp_rw [expand] at total
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h₁,h₂,h₃,h₄] at total
  let m : ℤ := a₄-2*a₃-a₂+2*a₁
  have eqInt : (24:ℤ) = (Nat.card G:ℤ)*m := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    dsimp [m]
    push_cast
    linarith only [total]
  have positive : 0 < (Nat.card G:ℤ) := by exact_mod_cast (Nat.card_pos (α := G))
  have pm : 0 ≤ m := by
    by_contra! hm
    have := mul_neg_of_pos_of_neg positive hm
    omega
  refine ⟨m.toNat,?_⟩
  exact_mod_cast (show (24:ℤ) = (Nat.card G:ℤ)*(m.toNat:ℤ) by simpa [Int.toNat_of_nonneg pm] using eqInt)

/-- Allow orientation reversal by passing to the kernel of the determinant.
The full group order divides 48, including groups with only rotations. -/
theorem orthogonal_order_dvd_48 {G : Type*} [Group G] [Finite G]
    (σ : G →* Matrix (Fin 3) (Fin 3) ℝ) (faithful : Function.Injective σ)
    (orth : ∀ g, (σ g).transpose * σ g = 1)
    (integral : ∀ g, ∃ t : ℤ, (σ g).trace = (t:ℝ)) : Nat.card G ∣ 48 := by
  let detHom : G →* ℝˣ := (Matrix.detMonoidHom.comp σ).toHomUnits
  let H := detHom.ker
  have ker (g : G) : g ∈ H ↔ (σ g).det = 1 := by
    change detHom g = 1 ↔ _
    exact Units.ext_iff
  have sign (g : G) : (σ g).det = 1 ∨ (σ g).det = -1 := by
    have h := congrArg Matrix.det (orth g)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  have ix : H.index ∣ 2 := by
    apply H.index_dvd_two_iff'.2
    by_cases reflect : ∃ a, (σ a).det = -1
    · obtain ⟨a,ha⟩ := reflect
      refine ⟨a,?_⟩
      intro b
      rcases sign b with hb|hb
      · exact Or.inr ((ker b).2 hb)
      · left
        apply (ker _).2
        rw [map_mul,Matrix.det_mul,ha,hb]
        norm_num
    · exact ⟨1,fun b => Or.inr ((ker b).2 ((sign b).resolve_right (fun e => reflect ⟨b,e⟩)))⟩
  have rot : Nat.card H ∣ 24 :=
    rotation_order_dvd_24 (σ.comp H.subtype) (faithful.comp Subtype.val_injective)
      (fun h => orth h.val) (fun h => (ker h.val).1 h.property) (fun h => integral h.val)
  rw [← H.index_mul_card]
  exact Nat.mul_dvd_mul ix rot

/-- A finite group acting faithfully by orthogonal matrices and preserving the
integer span of any real lattice basis has order dividing 48. The basis is
arbitrary and the action may reverse orientation. -/
theorem lattice_point_group_order_dvd_48 {G : Type*} [Group G] [Finite G]
    (σ : G →* Matrix (Fin 3) (Fin 3) ℝ) (faithful : Function.Injective σ)
    (orth : ∀ g, (σ g).transpose * σ g = 1)
    (B : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (preserves : ∀ (g : G) (z : Fin 3 → ℤ), ∃ w : Fin 3 → ℤ,
      (σ g).mulVec (B.val.mulVec (fun i => (z i:ℝ))) =
        B.val.mulVec (fun i => (w i:ℝ))) : Nat.card G ∣ 48 := by
  classical
  apply orthogonal_order_dvd_48 σ faithful orth
  intro g
  let unit (j i : Fin 3) : ℤ := if i=j then 1 else 0
  choose c hc using (fun j : Fin 3 => preserves g (unit j))
  let C : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c j i
  let R : M3 := C.map (fun n : ℤ => (n:ℝ))
  have col (j : Fin 3) : (B:M3).mulVec (fun i => (unit j i:ℝ)) = fun i => (B:M3) i j := by
    funext i
    simp [Matrix.mulVec, dotProduct, unit, mul_ite]
  have inter : σ g * (B:M3) = (B:M3) * R := by
    ext i j
    have v := hc j
    rw [col] at v
    exact congrFun v i
  have conjEq : σ g = (B:M3)*R*(↑B⁻¹:M3) := by
    rw [← inter, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨C.trace,?_⟩
  rw [conjEq, Matrix.trace_units_conj]
  simp [R,Matrix.trace_fin_three]

end IsohedralPolycube
