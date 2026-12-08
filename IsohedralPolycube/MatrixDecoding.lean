module

public import IsohedralPolycube.MatrixReduction
public import IsohedralPolycube.MatrixSemantics

@[expose] public section

/-! From the polynomial matrix tests to a frame of genuine Euclidean
isometries. The integer column witnesses give a lattice endomorphism.
Its determinant agrees with the rotation determinant, so it is unimodular. -/
noncomputable section

namespace IsohedralPolycube
open Search Matrix

private abbrev RM := Matrix Axis Axis ℝ
private abbrev IM := Matrix Axis Axis ℤ

theorem mat_compose (a b : Matrix Axis Axis ℝ) (x : V) :
    matPoint a (matPoint b x) = matPoint (a*b) x := by
  ext i
  simp [matPoint, Matrix.mul_apply, Axis, Fin.sum_univ_succ] <;> ring

theorem mat_identity (x : V) : matPoint (1 : Matrix Axis Axis ℝ) x = x := by
  ext i
  fin_cases i <;> simp [matPoint, Matrix.one_apply]

private theorem mat_add_point (a : RM) (x y : V) :
    matPoint a (x+y) = matPoint a x + matPoint a y := by
  ext i
  change _ = (matPoint a x) i + (matPoint a y) i
  simp [matPoint] <;> ring

private theorem mat_difference (a : RM) (x y : V) :
    matPoint a (x-y) = matPoint a x - matPoint a y := by
  ext i
  change _ = (matPoint a x) i - (matPoint a y) i
  simp [matPoint] <;> ring

private def matEquiv (a b : RM) (left : b*a=1) : V ≃ₗ[ℝ] V where
  toFun := matPoint a
  invFun := matPoint b
  left_inv x := by rw [mat_compose, left, mat_identity]
  right_inv x := by rw [mat_compose, mul_eq_one_comm.mp left, mat_identity]
  map_add' := mat_add_point a
  map_smul' r x := by
    ext i
    change _ = r * (matPoint a x) i
    simp [matPoint] <;> ring

def scalarProd (x y : V) : ℝ := x 0*y 0 + (x 1*y 1 + x 2*y 2)

theorem selfProd (x : V) : scalarProd x x = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [scalarProd, Axis, Fin.sum_univ_succ, pow_two, add_assoc]

theorem transposeDot (a : Matrix Axis Axis ℝ) (x y : V) :
    scalarProd (matPoint a x) y = scalarProd x (matPoint a.transpose y) := by
  simp [scalarProd, matPoint, Matrix.transpose_apply] <;> ring

private theorem mat_norm (a : RM) (orth : a.transpose*a = 1) (x : V) :
    ‖matPoint a x‖ = ‖x‖ := by
  have e : ‖matPoint a x‖^2 = ‖x‖^2 := by
    rw [← selfProd, transposeDot, mat_compose, orth, mat_identity, selfProd]
  exact le_antisymm (le_of_sq_le_sq e.le (norm_nonneg _)) (le_of_sq_le_sq e.ge (norm_nonneg _))

private def orthoRigid (a : RM) (orth : a.transpose*a=1) : Rigid where
  toEquiv := (matEquiv a a.transpose orth).toEquiv
  isometry_toFun := isometry_iff_dist_eq.mpr (fun x y => by
    change dist (matPoint a x) (matPoint a y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← mat_difference, mat_norm a orth])

private theorem matrix_single (a : RM) (k : Axis) :
    matPoint a (EuclideanSpace.single k (1:ℝ)) = matrixColumn a k := by
  ext i
  fin_cases k <;> simp [matPoint, matrixColumn, EuclideanSpace.single_apply]

private def intAction (m : IM) (h : IsUnit m.det) : Z3 ≃+ Z3 where
  toFun := m.mulVec
  invFun := (m⁻¹).mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul m h, Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv m h, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add m

private theorem mat_integer (m : IM) (z : Z3) :
    matPoint (m.map fun a => (a : ℝ)) (zvec z) = zvec (m.mulVec z) := by
  ext i
  simp [matPoint, zvec, Matrix.mulVec, dotProduct, Axis, Fin.sum_univ_succ,
    Matrix.map_apply, add_assoc]

/-- The integral column map conjugated to an orthogonal matrix by a real
lattice basis has determinant +1 or -1, hence induces an additive equivalence
of the full integer lattice. -/
private theorem lattice_action (B Q : RM) (hn : B.det ≠ 0) (orth : Q.transpose * Q = 1)
    (cols : ∀ k : Axis, ∃ z : Z3, matPoint Q (matrixColumn B k) = matPoint B (zvec z)) :
    ∃ a : Z3 ≃+ Z3, ∀ z : Z3, matPoint Q (matPoint B (zvec z)) = matPoint B (zvec (a z)) := by
  classical
  choose col hcol using cols
  let m : IM := fun i j => col j i
  let mr : RM := m.map fun t => (t : ℝ)
  have comm : Q*B = B*mr := by
    ext i j
    have eqn := congrArg (fun t : V => t i) (hcol j)
    simpa [Matrix.mul_apply, Axis, Fin.sum_univ_succ, matPoint, matrixColumn, zvec,
      mr,m, Matrix.map, add_assoc] using eqn
  have deteq := congrArg Matrix.det comm
  have castdet : (m.det : ℝ) = mr.det := Int.cast_det m
  rw [Matrix.det_mul, Matrix.det_mul, ← castdet, mul_comm B.det] at deteq
  have hm : Q.det = (m.det : ℝ) := mul_right_cancel₀ hn deteq
  have hq := congrArg Matrix.det orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hm] at hq
  have hi : m.det * m.det = 1 := by exact_mod_cast hq
  have hu : IsUnit m.det := ⟨⟨m.det,m.det,hi,hi⟩,rfl⟩
  refine ⟨intAction m hu, fun z => ?_⟩
  rw [mat_compose, comm, ← mat_compose]
  change matPoint B (matPoint (m.map fun t => (t : ℝ)) (zvec z)) = _
  rw [mat_integer] <;> rfl

/-- Every satisfying assignment for the matrix-only tests decodes into a
Euclidean lattice basis and rigid placements. The column witnesses act by
automorphisms of the integer lattice, including orientation-reversing ones. -/
theorem matrixDecoding : MatrixDecoding := by
  intro P s hs hc q hq v tests
  obtain ⟨he,hfro,_hdet,hbase,hrot,hlat⟩ := tests
  let B : RM := coefficients v basisVars
  let E : RM := coefficients v inverseVars
  let Q : Fin q → RM := fun i => coefficients v (rotVars i.val)
  let t : Fin q → V := fun i => numericPoint v (offsetVars i.val)
  let base : Fin q := ⟨0,hq⟩
  have eb : E*B=1 := (eqId_numeric _ _ _).1 he
  have hn : B.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse eb
  have charts (i : Fin q) : (Q i).transpose * Q i = 1 ∧ ‖t i‖^2 ≤ (2000*(s.length:ℝ))^2 :=
    (rigidTest_numeric _ _ _).1 ((allF_spec _ _ _).1 hrot i.val (List.mem_range.mpr i.isLt))
  obtain ⟨tzero, qzero⟩ := (baseTest_numeric v).1 hbase
  let F : Frame q := {
    basis := matEquiv B E eb
    move := fun i => (orthoRigid (Q i) (charts i).1).trans (slide (t i))
    base := base
    base_move := by
      apply IsometryEquiv.ext
      intro x
      change matPoint (coefficients v (rotVars 0)) x + numericPoint v (offsetVars 0) = x
      rw [qzero,tzero,mat_identity,add_zero] }
  have c : FrameCoordinates F v := by
    constructor
    · intro x; rfl
    · intro x; rfl
    · intro i x
      apply (F.move i).injective
      rw [(F.move i).apply_symm_apply]
      change matPoint (Q i) (matPoint (Q i).transpose (x - t i)) + t i = x
      rw [mat_compose, mul_eq_one_comm.mp (charts i).1, mat_identity, sub_add_cancel]
  have hcard : s.length = P.cells.card := (card_eq_length s hs).symm.trans (congrArg Finset.card hc)
  have fB := (frobenius_numeric v basisVars (1000*(s.length : ℚ))).1 hfro.1
  have fE := (frobenius_numeric v inverseVars 10).1 hfro.2
  refine ⟨F,c,?_,?_,?_,?_⟩
  · change (∑ j : Axis, ‖matPoint B (EuclideanSpace.single j 1)‖^2) ≤ _
    simp only [matrix_single]
    simpa [B,hcard] using fB
  · change (∑ j : Axis, ‖matPoint E (EuclideanSpace.single j 1)‖^2) ≤ _
    simp only [matrix_single]
    simpa [E] using fE
  · intro i
    have z0 : matPoint (Q i) 0 = 0 := by ext j; simp [matPoint]
    change ‖matPoint (Q i) 0 + t i‖ ≤ _
    rw [z0,zero_add,← hcard]
    exact le_of_sq_le_sq (charts i).2 (by positivity)
  · intro i
    have lat := (latticeTest_numeric v q _).1 hlat i
    obtain ⟨a,ha⟩ := lattice_action B (Q i) hn (charts i).1
      (fun k => (lat k).imp (fun _ hz => hz.2))
    refine ⟨a,?_⟩
    intro x z
    change matPoint (Q i) (x + matPoint B (zvec z)) + t i =
      matPoint (Q i) x + t i + matPoint B (zvec (a z))
    rw [mat_add_point, ha]
    abel

/-- A branch satisfying the implemented search formula supplies all geometric
data for an actual isohedral tiling. No crystal extraction or algorithmic
decision theorem is required in this direction. -/
theorem sentence_sound (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) → HasIsohedralTiling (shape P.cells) := by
  intro h
  obtain ⟨j,_,hb⟩ := (Search.anyF_spec _ _ _).1 h
  obtain ⟨F,b,⟨a⟩,c⟩ := branchSoundness_of_matrices matrixDecoding P s hs hc (j+1) (Nat.zero_lt_succ _) hb
  exact F.sound b a c

end IsohedralPolycube
