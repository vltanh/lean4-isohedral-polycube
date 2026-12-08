module

public import IsohedralPolycube.SpatialSemantics

@[expose] public section

noncomputable section

namespace IsohedralPolycube.Search

/-- The kth column of a real matrix, regarded as a Euclidean vector. -/
def matrixColumn (M : Matrix Axis Axis ℝ) (k : Axis) : V := WithLp.toLp 2 fun i => M i k

private theorem axes_sem (v : ℕ → ℝ) (p : Axis → Formula) :
    (allF axes p).TrueAt v ↔ ∀ i : Axis, (p i).TrueAt v := by
  rw [allF_spec]
  constructor
  · intro h i
    apply h
    fin_cases i <;> simp [axes]
  · exact fun h i _ => h i

private theorem vecEq_sem (v : ℕ → ℝ) (a b : Vec) :
    (eqV a b).TrueAt v ↔ numericPoint v a = numericPoint v b := by
  unfold eqV
  rw [axes_sem]
  constructor
  · intro h; ext i; exact h i
  · intro h i; exact congrArg (fun x : V => x i) h

private theorem val_dot (v : ℕ → ℝ) (x y : Vec) :
    (dot x y).val v = ∑ i : Axis, (x i).val v*(y i).val v := by
  simp [dot, sum3, Term.val, Axis, Fin.sum_univ_succ, add_assoc]

private theorem val_dot_self (v : ℕ → ℝ) (x : Vec) :
    (dot x x).val v = ‖numericPoint v x‖^2 := by
  rw [val_dot, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (x i).val v * (x i).val v = (x i).val v ^ 2
  ring

private theorem entry_sem (v : ℕ → ℝ) (a b : Mat) (i j : Axis) :
    (Formula.eq (dot (a i) (tr b j)) (.const (if i=j then 1 else 0))).TrueAt v ↔
      ((coefficients v a : Matrix Axis Axis ℝ) * coefficients v b) i j =
        (1 : Matrix Axis Axis ℝ) i j := by
  change (dot (a i) (tr b j)).val v = ((if i=j then 1 else 0 : ℚ):ℝ) ↔ _
  rw [val_dot,Matrix.mul_apply,Matrix.one_apply]
  by_cases he : i=j <;> simp [he,coefficients,tr]

/-- The nine polynomial equations express a matrix product equal to the identity. -/
theorem eqId_numeric (v : ℕ → ℝ) (a b : Mat) :
    (eqId a b).TrueAt v ↔ (coefficients v a : Matrix Axis Axis ℝ) * coefficients v b = 1 := by
  unfold eqId
  simp_rw [axes_sem,entry_sem]
  constructor
  · intro h; exact Matrix.ext (fun i j => h i j)
  · intro h i j; exact congrFun (congrFun h i) j

/-- Frobenius tests sum the squared Euclidean lengths of all matrix columns. -/
theorem frobenius_numeric (v : ℕ → ℝ) (a : Mat) (r : ℚ) :
    (frobenius a r).TrueAt v ↔
      (∑ j : Axis, ‖matrixColumn (coefficients v a) j‖^2) ≤ (r:ℝ)^2 := by
  have hsum : (sum3 (fun i => dot (a i) (a i))).val v =
      ∑ j : Axis, ‖matrixColumn (coefficients v a) j‖^2 := by
    simp [sum3,Term.val,dot,EuclideanSpace.real_norm_sq_eq,matrixColumn,
      coefficients,Axis,Fin.sum_univ_succ] <;> ring
  change (sum3 (fun i => dot (a i) (a i))).val v ≤ ((r*r : ℚ):ℝ) ↔ _
  rw [hsum,Rat.cast_mul,pow_two]

private theorem det_numeric (v : ℕ → ℝ) (a : Mat) :
    (det3 a).val v = (coefficients v a : Matrix Axis Axis ℝ).det := by
  rw [Matrix.det_fin_three]
  simp [det3,sub,Term.val,coefficients] <;> ring

/-- The disjuncts allow either orientation of the lattice basis. -/
theorem detTest_numeric (v : ℕ → ℝ) (size : ℚ) :
    (detTest size).TrueAt v ↔
      (coefficients v basisVars : Matrix Axis Axis ℝ).det = (size:ℝ) ∨
        (coefficients v basisVars : Matrix Axis Axis ℝ).det = -(size:ℝ) := by
  simp [detTest,Formula.TrueAt,Term.val,det_numeric]

private theorem identity_sem (v : ℕ → ℝ) (A : Mat) :
    (allF axes (fun i => allF axes fun j =>
      .eq (A i j) (.const (if i=j then 1 else 0)))).TrueAt v ↔
    (coefficients v A : Matrix Axis Axis ℝ) = 1 := by
  simp_rw [axes_sem]
  constructor
  · intro h
    ext i j
    have hij := h i j
    by_cases e : i=j <;> simpa [coefficients,Formula.TrueAt,Term.val,Matrix.one_apply,e] using hij
  · intro h i j
    have hij := congrArg (fun M : Matrix Axis Axis ℝ => M i j) h
    by_cases e : i=j <;> simpa [coefficients,Formula.TrueAt,Term.val,Matrix.one_apply,e] using hij

/-- Base normalization fixes the first orientation and translation to identity and zero. -/
theorem baseTest_numeric (v : ℕ → ℝ) :
    baseTest.TrueAt v ↔ numericPoint v (offsetVars 0) = 0 ∧
      (coefficients v (rotVars 0) : Matrix Axis Axis ℝ) = 1 := by
  change ((eqV (offsetVars 0) zeroV).TrueAt v ∧ _) ↔ _
  have hz : numericPoint v zeroV = 0 := by ext i; simp [numericPoint,zeroV,Term.val]
  rw [vecEq_sem,hz,identity_sem]

/-- Orthogonality permits reflections. The offset bound is the squared Euclidean norm. -/
theorem rigidTest_numeric (v : ℕ → ℝ) (n i : ℕ) :
    (rigidTest n i).TrueAt v ↔
      (coefficients v (rotVars i) : Matrix Axis Axis ℝ).transpose * coefficients v (rotVars i) = 1 ∧
        ‖numericPoint v (offsetVars i)‖^2 ≤ (2000*(n:ℝ))^2 := by
  change ((eqId (tr (rotVars i)) (rotVars i)).TrueAt v ∧
    (dot (offsetVars i) (offsetVars i)).val v ≤ (((2000*(n:ℚ))^2:ℚ):ℝ)) ↔ _
  rw [eqId_numeric,val_dot_self]
  push_cast <;> rfl

private theorem column_eq_sem (v : ℕ → ℝ) (i : ℕ) (k : Axis) (z : Z3) :
    (eqV (act (rotVars i) (tr basisVars k)) (act basisVars (integerV z))).TrueAt v ↔
      matPoint (coefficients v (rotVars i)) (matrixColumn (coefficients v basisVars) k) =
      matPoint (coefficients v basisVars) (zvec z) := by
  rw [vecEq_sem]
  have hi : numericPoint v (integerV z) = zvec z := by
    ext j
    change (((z j : ℤ):ℚ):ℝ) = (z j : ℝ)
    norm_num
  change _ = matPoint (coefficients v basisVars) (numericPoint v (integerV z)) ↔ _
  rw [hi] <;> rfl

/-- Lattice preservation checks each rotation on every basis column, with an
integer coordinate vector drawn from the actual bounded disjunction. -/
theorem latticeTest_numeric (v : ℕ → ℝ) (q : ℕ) (sh : List Z3) :
    (latticeTest q sh).TrueAt v ↔ ∀ (i : Fin q) (k : Axis), ∃ z ∈ sh,
      matPoint (coefficients v (rotVars i.val)) (matrixColumn (coefficients v basisVars) k) =
      matPoint (coefficients v basisVars) (zvec z) := by
  unfold latticeTest
  rw [allF_spec]
  simp_rw [axes_sem,anyF_spec,column_eq_sem]
  constructor
  · intro h i k; exact h i.val (List.mem_range.mpr i.isLt) k
  · intro h i hi k; exact h ⟨i,List.mem_range.mp hi⟩ k

end IsohedralPolycube.Search
