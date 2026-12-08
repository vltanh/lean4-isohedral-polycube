module

public import IsohedralPolycube.Geometry

@[expose] public section

noncomputable section

namespace IsohedralPolycube

private theorem adjacent_step {a b : Z3} (h : adjacent a b) (k : Axis) :
    |a k - b k| ≤ 1 := by
  obtain ⟨j, hj, rest⟩ := h
  by_cases eq : k = j
  · subst k; exact hj.le
  · simp [rest k eq]

/-- Each integer level between two occupied coordinates is occupied: an
adjacency step changes any chosen coordinate by at most one. -/
private theorem coordinate_levels (P : Polycube) (k : Axis)
    {a b : Z3} (ha : a ∈ P.cells) (hb : b ∈ P.cells) :
    Finset.Icc (a k) (b k) ⊆ P.cells.image (fun c => c k) := by
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_contra missing
  have avoid (v : {c // c ∈ P.cells}) : v.val k ≠ m := by
    intro e
    exact missing (Finset.mem_image.mpr ⟨v.val,v.property,e⟩)
  let start : {c // c ∈ P.cells} := ⟨a,ha⟩
  have below {v : {c // c ∈ P.cells}}
      (p : Relation.ReflTransGen (fun x y : {c // c ∈ P.cells} => adjacent x.val y.val) start v) :
      v.val k < m := by
    induction p with
    | refl => exact lt_of_le_of_ne lo (avoid start)
    | @tail x y _ hxy ih =>
      have step := (abs_le.mp (adjacent_step hxy k)).1
      have hy := avoid y
      omega
  exact (not_lt_of_ge hi) (below (P.connected start ⟨b,hb⟩))

private theorem coordinate_span (P : Polycube) {a b : Z3} (ha : a ∈ P.cells) (hb : b ∈ P.cells)
    (k : Axis) : |a k - b k| ≤ (P.cells.card : ℤ) - 1 := by
  have one {v w : Z3} (hv : v ∈ P.cells) (hw : w ∈ P.cells) :
      w k - v k ≤ (P.cells.card : ℤ)-1 := by
    have h := (Finset.card_le_card (coordinate_levels P k hv hw)).trans Finset.card_image_le
    rw [Int.card_Icc] at h
    omega
  exact abs_le.mpr ⟨by have := one ha hb; omega, one hb ha⟩

/-- In a face-connected n-voxel union centred at the mean of its cell
centres, each point has Euclidean norm at most 2n. -/
theorem Polycube.shape_norm_le (P : Polycube) {x : V} (hx : x ∈ shape P.cells) :
    ‖x‖ ≤ 2*(P.cells.card : ℝ) := by
  obtain ⟨a,ha,hx⟩ := hx
  let n : ℝ := P.cells.card
  have pos : 0 < n := by
    dsimp [n]
    exact_mod_cast Finset.card_pos.mpr P.nonempty
  have box (k : Axis) : |x k| ≤ n := by
    have each (c : Z3) (hc : c ∈ P.cells) : |(a k : ℝ)-(c k : ℝ)| ≤ n-1 := by
      dsimp [n]
      exact_mod_cast coordinate_span P ha hc k
    have total : |∑ c ∈ P.cells, ((a k : ℝ)-(c k : ℝ))| ≤ n*(n-1) := by
      calc
        _ ≤ ∑ c ∈ P.cells, |(a k : ℝ)-(c k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ P.cells, (n-1) := Finset.sum_le_sum each
        _ = _ := by simp [n, nsmul_eq_mul]; ring
    have sum_eq : (∑ c ∈ P.cells, ((a k : ℝ)-(c k : ℝ))) =
        n*((a k : ℝ)-(centre P.cells) k) := by
      change _ = n*((a k : ℝ) - (∑ c ∈ P.cells, (c k : ℝ)) / n)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]
      field_simp [show (P.cells.card : ℝ) ≠ 0 from pos.ne'] <;> ring
    rw [sum_eq, abs_mul, abs_of_pos pos] at total
    have centreBound : |(a k : ℝ) - (centre P.cells) k| ≤ n-1 := (mul_le_mul_iff_right₀ pos).mp total
    have cellBound : |x k + (centre P.cells) k - (a k : ℝ)| ≤ 1/2 := hx k
    calc
      |x k| = |(x k + (centre P.cells) k - (a k : ℝ)) + ((a k : ℝ) - (centre P.cells) k)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ n := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have sq (i : Axis) : x i ^ 2 ≤ n^2 := sq_le_sq' (abs_le.mp (box i)).1 (abs_le.mp (box i)).2
  calc
    _ ≤ ∑ _i : Axis, n^2 := Finset.sum_le_sum (fun i _ => sq i)
    _ ≤ (2*(P.cells.card : ℝ))^2 := by simp [Axis, n]; nlinarith [sq_nonneg (P.cells.card : ℝ)]

private theorem coordinate_of_norm (x : V) (k : Axis) : |x k| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k

/-- A three-column linear map of Frobenius norm at most D maps a coordinate
box of radius r into the Euclidean ball of radius 2rD. -/
private theorem frobenius_box (A : V ≃ₗ[ℝ] V) (x : V) {r D : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hx : ∀ k, |x k| ≤ r)
    (bound : ∑ j : Axis, ‖A (EuclideanSpace.single j (1 : ℝ))‖^2 ≤ D^2) :
    ‖A x‖ ≤ r*(2*D) := by
  let e (j : Axis) := EuclideanSpace.single j (1 : ℝ)
  let col (j : Axis) := ‖A (e j)‖
  have hcol (i : Axis) : 0 ≤ col i := norm_nonneg _
  have squares : col 0 ^ 2 + col 1 ^ 2 + col 2 ^ 2 ≤ D^2 := by
    simpa [col, e, Axis, Fin.sum_univ_succ, add_assoc] using bound
  have colSum : col 0 + col 1 + col 2 ≤ 2*D := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [squares, sq_nonneg (col 0-col 1), sq_nonneg (col 1-col 2),
      sq_nonneg (col 0-col 2), sq_nonneg D]
  have expansion : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    ext k
    fin_cases k <;> simp [e, PiLp.single_apply]
  have image : A x = x 0 • A (e 0) + x 1 • A (e 1) + x 2 • A (e 2) := by
    calc
      _ = A (x 0 • e 0 + x 1 • e 1 + x 2 • e 2) := congrArg A expansion
      _ = _ := by simp
  rw [image]
  calc
    _ ≤ ‖x 0 • A (e 0)‖ + ‖x 1 • A (e 1)‖ + ‖x 2 • A (e 2)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |x 0| * col 0 + |x 1| * col 1 + |x 2| * col 2 := by
      simp only [norm_smul, Real.norm_eq_abs, col]
    _ ≤ r*col 0 + r*col 1 + r*col 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hx 0) (hcol 0))
        (mul_le_mul_of_nonneg_right (hx 1) (hcol 1))) (mul_le_mul_of_nonneg_right (hx 2) (hcol 2))
    _ = r*(col 0 + col 1 + col 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left colSum hr

/-- Frobenius bounds on the basis and inverse basis, together with bounds
on representative origins, give the coordinate estimates for the finite shift search. -/
theorem Frame.bounds_of_frobenius {q : ℕ} (F : Frame q) (P : Polycube)
    (basis : (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2)
    (inverse : (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2)
    (moves : ∀ i, ‖F.move i 0‖ ≤ 2000*(P.cells.card : ℝ)) :
    F.Bounds (shape P.cells) P.cells.card := by
  constructor
  · rintro i _ ⟨y, hy, rfl⟩ k
    have ee : ‖F.move i y - F.move i 0‖ = ‖y‖ := by
      simpa only [dist_eq_norm, sub_zero] using (F.move i).dist_eq y 0
    have norm : ‖F.move i y‖ ≤ ‖y‖ + ‖F.move i 0‖ := calc
      _ = ‖(F.move i y - F.move i 0) + F.move i 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [ee])
    exact (coordinate_of_norm _ _).trans (by linarith [norm, P.shape_norm_le hy, moves i])
  · intro x hx k
    have coord (j : Axis) : |F.basis.symm x j| ≤ 1 := by
      rw [abs_of_nonneg (hx j).1]
      exact (hx j).2.le
    have h := frobenius_box F.basis (F.basis.symm x) (by norm_num : (0 : ℝ) ≤ 1) (by positivity) coord basis
    rw [F.basis.apply_symm_apply] at h
    exact (coordinate_of_norm _ _).trans (by linarith)
  · intro z r box k
    have hr : 0 ≤ r := (abs_nonneg _).trans (box 0)
    have h := frobenius_box F.basis.symm (F.shift z) hr (by norm_num : (0 : ℝ) ≤ 10) box inverse
    have he : F.basis.symm (F.shift z) = zvec z := F.basis.symm_apply_apply _
    rw [he] at h
    have hh : |(z k : ℝ)| ≤ ‖zvec z‖ := coordinate_of_norm (zvec z) k
    linarith

/-- Every point in the half-open basis cell has Euclidean norm at most
twice the Frobenius bound of the basis. -/
theorem Frame.norm_le_of_mem_cell {q : ℕ} (F : Frame q) {x : V} (hx : x ∈ F.cell)
    {D : ℝ} (hD : 0 ≤ D)
    (hB : (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ D^2) :
    ‖x‖ ≤ 2*D := by
  have coord (j : Axis) : |F.basis.symm x j| ≤ 1 := by
    rw [abs_of_nonneg (hx j).1]
    exact (hx j).2.le
  have h := frobenius_box F.basis (F.basis.symm x) (by norm_num : (0:ℝ) ≤ 1) hD coord hB
  simpa only [F.basis.apply_symm_apply, one_mul] using h

end IsohedralPolycube
