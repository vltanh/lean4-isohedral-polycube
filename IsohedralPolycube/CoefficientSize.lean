module

public import IsohedralPolycube.InputSize

@[expose] public section

namespace IsohedralPolycube

/-- The little-endian data in the self-delimiting code has precisely the
standard binary width, including width zero for zero. -/
theorem bits_length_le_iff (n k : ℕ) : (bits n).length ≤ k ↔ n < 2^k := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [bits,hn]
    · rw [bits, dite_eq_right hn]
      simp [hn]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [bits,hn]
    · rw [bits, dite_eq_right hn, List.length_cons, Nat.succ_le_succ_iff, ih, pow_succ]
      omega

theorem termCode_const_length (c : ℚ) : (termCode (.const c)).length =
    5 + 2*(bits c.num.natAbs).length + 2*(bits c.den).length := by
  simp [termCode,natCode,intCode] <;> omega

theorem coordinate_digit_bound (s : List Z3) (z : Z3) (hz : z ∈ s) (j : Axis) :
    (bits (z j).natAbs).length ≤ coordinateDigits s := by
  induction s with
  | nil => simp at hz
  | cons a s ih =>
    simp only [List.mem_cons] at hz
    change _ ≤ ((bits (a 0).natAbs).length + (bits (a 1).natAbs).length +
      (bits (a 2).natAbs).length) + coordinateDigits s
    rcases hz with rfl | hs
    · fin_cases j
      · change (bits (z 0).natAbs).length ≤ _
        omega
      · change (bits (z 1).natAbs).length ≤ _
        omega
      · change (bits (z 2).natAbs).length ≤ _
        omega
    · have := ih hs; omega

private theorem sum_natAbs_le (s : List Z3) (j : Axis) (M : ℕ)
    (h : ∀ a ∈ s, (a j).natAbs ≤ M) :
    (s.map (fun a : Z3 => a j)).sum.natAbs ≤ s.length*M := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (by omega)

private theorem normalized_size (n : ℤ) (d : ℕ) (hd : d ≠ 0) :
    (mkRat n d).num.natAbs ≤ n.natAbs ∧ (mkRat n d).den ≤ d := by
  obtain ⟨m, hm, hn, he⟩ := Rat.mkRat_num_den hd (show mkRat n d = _ by rfl)
  have hnum := Nat.le_mul_of_pos_right (mkRat n d).num.natAbs (Nat.pos_of_ne_zero hm)
  have hden := Nat.le_mul_of_pos_right (mkRat n d).den (Nat.pos_of_ne_zero hm)
  have h₁ : ((mkRat n d).num * (m : ℤ)).natAbs = n.natAbs := congrArg Int.natAbs hn.symm
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h₁
  exact ⟨hnum.trans_eq h₁, hden.trans_eq he.symm⟩

private theorem centered_repr (s : List Z3) (z : Z3) (j : Axis) (hs : s.length ≠ 0) :
    Search.centroidCoordinate s j - (z j : ℚ) =
      mkRat ((s.map (fun a => a j)).sum - z j*(s.length:ℤ)) s.length := by
  have eqSum (xs : List Z3) : (((xs.map (fun a => a j)).sum : ℤ) : ℚ) =
      (xs.map (fun a => (a j : ℚ))).sum := by
    induction xs with
    | nil => simp
    | cons a s ih => simp [ih]
  have hd : (s.length : ℚ) ≠ 0 := by exact_mod_cast hs
  rw [Search.centroidCoordinate, Rat.mkRat_eq_div, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, eqSum s]
  field_simp <;> ring

/-- The shifted centroid is the only search coefficient built from arbitrarily
large input coordinates. Both its reduced numerator and denominator have
linear binary width, even on disconnected input or input with repetitions. -/
theorem centered_coefficient_width (s : List Z3) (z : Z3) (hz : z ∈ s) (j : Axis) :
    let L := (voxelsCode s).length
    let r := Search.centroidCoordinate s j - (z j : ℚ)
    (bits r.num.natAbs).length ≤ 2*L+1 ∧ (bits r.den).length ≤ L := by
  let L := (voxelsCode s).length
  let M := 2^L
  have sz := voxelsCode_length s
  have n : s.length < M := (bits_length_le_iff _ _).1 (by dsimp [L]; omega)
  have coord (a : Z3) (ha : a ∈ s) : (a j).natAbs < M := by
    apply (bits_length_le_iff _ _).1
    have := coordinate_digit_bound s a ha j
    dsimp [L]
    omega
  let N : ℤ := (s.map (fun a => a j)).sum - z j*(s.length : ℤ)
  have raw : N.natAbs ≤ s.length*M + s.length*M := by
    have hsum := sum_natAbs_le s j M (fun a ha => (coord a ha).le)
    have hprod : (z j*(s.length : ℤ)).natAbs ≤ s.length*M := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (coord z hz).le
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hsum hprod)
  have hs : s.length ≠ 0 := (List.length_pos_iff.mpr (List.ne_nil_of_mem hz)).ne'
  have hnorm := normalized_size N s.length hs
  have hp : s.length*M < M*M := Nat.mul_lt_mul_of_pos_right n (by positivity)
  have sq : M*M+M*M = 2^(2*L+1) := by
    change 2^L*2^L + 2^L*2^L = 2^(2*L+1)
    rw [pow_succ, two_mul, pow_add]
    ring
  dsimp only
  rw [centered_repr s z j hs]
  constructor
  · apply (bits_length_le_iff _ _).2
    change (mkRat N s.length).num.natAbs < _
    rw [← sq]
    omega
  · apply (bits_length_le_iff _ _).2
    exact hnorm.2.trans_lt n

/-- Bit length including the constant tag, the numerator sign and both
self-delimiting magnitude fields. -/
theorem centered_coefficient_code_length (s : List Z3) (z : Z3) (hz : z ∈ s) (j : Axis) :
    (termCode (.const (Search.centroidCoordinate s j - (z j : ℚ)))).length ≤
      6*(voxelsCode s).length+7 := by
  obtain ⟨hn,hd⟩ := centered_coefficient_width s z hz j
  rw [termCode_const_length]
  omega

end IsohedralPolycube
