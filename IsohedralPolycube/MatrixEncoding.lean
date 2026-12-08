module

public import IsohedralPolycube.MatrixReduction
public import IsohedralPolycube.MatrixSemantics

@[expose] public section

noncomputable section

namespace IsohedralPolycube
open Search

private abbrev RMat := Matrix Axis Axis ℝ
def unit (j : Axis) : V := EuclideanSpace.single j (1 : ℝ)
private abbrev stdBasis := (EuclideanSpace.basisFun Axis ℝ).toBasis

def entries (L : V →ₗ[ℝ] V) : Matrix Axis Axis ℝ := fun i j => (L (unit j)) i

theorem entries_toMatrix (L : V →ₗ[ℝ] V) :
    entries L = LinearMap.toMatrix (EuclideanSpace.basisFun Axis ℝ).toBasis
      (EuclideanSpace.basisFun Axis ℝ).toBasis L := by
  ext i j
  simp only [entries, LinearMap.toMatrix_apply, stdBasis, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, unit]

private theorem entries_column (L : V →ₗ[ℝ] V) (j : Axis) :
    matrixColumn (entries L) j = L (unit j) := by ext k <;> rfl

theorem entries_act (L : V →ₗ[ℝ] V) (x : V) :
    matPoint (entries L) x = L x := by
  have ex : x = x 0 • unit 0 + (x 1 • unit 1 + x 2 • unit 2) := by
    ext i
    fin_cases i <;> simp [unit, EuclideanSpace.single_apply]
  have im : L x = x 0 • L (unit 0) + (x 1 • L (unit 1) + x 2 • L (unit 2)) := by
    calc
      _ = L (x 0 • unit 0 + (x 1 • unit 1 + x 2 • unit 2)) := congrArg L ex
      _ = _ := by simp
  ext j
  have hj := congrArg (fun y : V => y j) im
  change (L x) j = x 0*(L (unit 0)) j + (x 1*(L (unit 1)) j + x 2*(L (unit 2)) j) at hj
  change (L (unit 0)) j*x 0 + ((L (unit 1)) j*x 1 + (L (unit 2)) j*x 2) = (L x) j
  rw [hj]
  ring

private theorem entries_inverse (L : V ≃ₗ[ℝ] V) :
    entries L.symm.toLinearMap * entries L.toLinearMap = 1 := by
  rw [entries_toMatrix, entries_toMatrix, ← LinearMap.toMatrix_comp]
  have h : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.symm_apply_apply x
  rw [h, LinearMap.toMatrix_id]

private theorem entries_transpose (U : V ≃ₗᵢ[ℝ] V) :
    (entries U.toLinearEquiv.toLinearMap).transpose = entries U.symm.toLinearEquiv.toLinearMap := by
  ext i j
  have coord (v : V) (k : Axis) : inner ℝ (unit k) v = v k := by
    simp [unit, EuclideanSpace.inner_single_left]
  change (U (unit i)) j = (U.symm (unit j)) i
  calc
    _ = inner ℝ (unit j) (U (unit i)) := (coord _ _).symm
    _ = inner ℝ (U (unit i)) (unit j) := real_inner_comm _ _
    _ = inner ℝ (unit i) (U.symm (unit j)) := U.inner_map_eq_flip _ _
    _ = _ := coord _ _

private theorem entries_det (L : V ≃ₗ[ℝ] V) : (entries L.toLinearMap).det = LinearMap.det L.toLinearMap := by
  rw [entries_toMatrix, LinearMap.det_toMatrix]

/-- A frame whose basis is described by the coefficient block has precisely
the determinant computed by the formula's three-by-three determinant test. -/
theorem Search.FrameCoordinates.det_basis {q : ℕ} {F : Frame q} {v : ℕ → ℝ}
    (h : FrameCoordinates F v) :
    (coefficients v basisVars : Matrix Axis Axis ℝ).det = LinearMap.det F.basis.toLinearMap := by
  have repr : (coefficients v basisVars : RMat) = entries F.basis.toLinearMap := by
    ext i j
    have e := congrArg (fun x : V => x i) (h.basis (unit j))
    fin_cases j <;> simpa [matPoint, entries, unit, EuclideanSpace.single_apply] using e
  rw [repr, entries_det]

/-- Every coefficient slot has one address in the bound prefix of the branch.
The four constructors distinguish basis, inverse, rotations, and translations. -/
private inductive Slot (q : ℕ) where
  | basis (i j : Axis)
  | inverse (i j : Axis)
  | rotation (k : Fin q) (i j : Axis)
  | offset (k : Fin q) (i : Axis)

private def Slot.addr {q : ℕ} : Slot q → ℕ
  | .basis i j => 3*i.val+j.val
  | .inverse i j => 9+3*i.val+j.val
  | .rotation k i j => 18+12*k.val+3*i.val+j.val
  | .offset k i => 27+12*k.val+i.val

private theorem addr_injective {q : ℕ} : Function.Injective (Slot.addr (q := q)) := by
  intro a b eqn
  cases a <;> cases b <;> simp only [Slot.addr] at eqn
  all_goals first | omega | (congr 1 <;> apply Fin.ext <;> omega)

private theorem addr_below {q : ℕ} (a : Slot q) : a.addr < pointStart q := by
  cases a <;> simp only [Slot.addr, pointStart] <;> omega

private theorem write_blocks {q : ℕ} (B E : RMat) (R : Fin q → RMat) (t : Fin q → V) :
    ∃ v : ℕ → ℝ, (∀ j, pointStart q ≤ j → v j = 0) ∧
      coefficients v basisVars = B ∧ coefficients v inverseVars = E ∧
      (∀ i : Fin q, coefficients v (rotVars i.val) = R i) ∧
      ∀ i : Fin q, numericPoint v (offsetVars i.val) = t i := by
  classical
  let data : Slot q → ℝ
    | .basis i j => B i j
    | .inverse i j => E i j
    | .rotation k i j => R k i j
    | .offset k i => t k i
  let v (j : ℕ) := if h : ∃ a : Slot q, a.addr = j then data (Classical.choose h) else 0
  have at_slot (a : Slot q) : v a.addr = data a := by
    have h : ∃ b : Slot q, b.addr = a.addr := ⟨a,rfl⟩
    dsimp only [v]
    rw [dif_pos h, addr_injective (Classical.choose_spec h)]
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h
    apply dif_neg
    rintro ⟨a,rfl⟩
    exact (not_lt_of_ge h) (addr_below a)
  · funext i j
    simpa only [coefficients, basisVars, matAt, Term.val, Slot.addr, data, Nat.zero_add]
      using at_slot (.basis i j)
  · funext i j; exact at_slot (.inverse i j)
  · intro k; funext i j; exact at_slot (.rotation k i j)
  · intro k; ext i; exact at_slot (.offset k i)

private theorem bounded_column {P : Polycube} (C : Crystal P) (i : Fin C.q) (k : Axis) :
    ∃ z : Z3, Frame.Small P.cells.card z ∧
      (C.f.move i).toRealLinearIsometryEquiv (C.f.basis (unit k)) = C.f.basis (zvec z) := by
  let a : Z3 := fun j => if j=k then 1 else 0
  have ea : zvec a = unit k := by
    ext j
    by_cases h : j=k <;> simp [zvec, a, unit, EuclideanSpace.single_apply, h]
  let z := C.table.linear i a
  have physical :
      (C.f.move i).toRealLinearIsometryEquiv (C.f.basis (unit k)) = C.f.shift z := by
    have h := C.table.transport i 0 a
    rw [zero_add] at h
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, ← ea]
    change C.f.move i (C.f.shift a) - C.f.move i 0 = _
    rw [h]
    abel
  refine ⟨z, ?_, physical⟩
  have colSq : ‖C.f.basis (unit k)‖^2 ≤ (1000*(P.cells.card : ℝ))^2 :=
    (Finset.single_le_sum (f := fun j : Axis => ‖C.f.basis (unit j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans C.basis_frobenius
  have col := le_of_sq_le_sq colSq (by positivity)
  have norm : ‖C.f.shift z‖ ≤ 1000*(P.cells.card : ℝ) := by
    rw [← physical, LinearIsometryEquiv.norm_map]
    exact col
  have bound (j : Axis) : |C.f.shift z j| ≤ 1000*(P.cells.card : ℝ) := by
    have h : |C.f.shift z j| ≤ ‖C.f.shift z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (C.f.shift z) j
    exact h.trans norm
  intro j
  have h := C.bounds.inverse_bound z _ bound j
  linarith [Nat.cast_nonneg (α := ℝ) P.cells.card]

/-- Every bounded crystal supplies all coefficients in the actual matrix
formula. Permuting the base to index zero makes its translation and linear
part equal to zero and the identity. All integer column images are inside the
enumerated shift box. -/
theorem matrixEncoding : MatrixEncoding := by
  classical
  intro P s hs hc C
  have pq : 0 < C.q := Nat.zero_lt_of_lt C.f.base.isLt
  letI : NeZero C.q := ⟨pq.ne'⟩
  let e : Equiv.Perm (Fin C.q) := Equiv.swap 0 C.f.base
  have eb : e 0 = C.f.base := Equiv.swap_apply_left _ _
  let g (i : Fin C.q) := C.f.move (e i)
  let U (i : Fin C.q) := (g i).toRealLinearIsometryEquiv
  let lin (i : Fin C.q) := (U i).toLinearEquiv.toLinearMap
  obtain ⟨v,tail,basis,inv,rots,offs⟩ := write_blocks (entries C.f.basis.toLinearMap)
    (entries C.f.basis.symm.toLinearMap) (fun i => entries (lin i)) (fun i => g i 0)
  have length : s.length = P.cells.card := (card_eq_length s hs).symm.trans (congrArg Finset.card hc)
  have g0 : g 0 = IsometryEquiv.refl V := by change C.f.move (e 0) = _; rw [eb,C.f.base_move]
  have l0 : lin 0 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (g 0).toRealLinearIsometryEquiv x = x
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, g0]
    change x - 0 = x
    exact sub_zero x
  refine ⟨e,v,tail,?_,?_⟩
  · refine ⟨(eqId_numeric _ _ _).2 ?_, ?_, (detTest_numeric _ _).2 ?_,
      (baseTest_numeric _).2 ?_, (allF_spec _ _ _).2 ?_, (latticeTest_numeric _ _ _).2 ?_⟩
    · rw [basis, inv]
      exact entries_inverse _
    · change (frobenius basisVars _).TrueAt v ∧ (frobenius inverseVars 10).TrueAt v
      constructor
      · apply (frobenius_numeric _ _ _).2
        rw [basis]
        simp only [entries_column]
        push_cast
        rw [length]
        exact C.basis_frobenius
      · apply (frobenius_numeric _ _ _).2
        rw [inv]
        simpa [entries_column, unit] using C.inverse_frobenius
    · rw [basis, entries_det]
      push_cast
      rw [length]
      have h := C.det_eq
      push_cast at h
      by_cases hd : 0 ≤ LinearMap.det C.f.basis.toLinearMap
      · exact Or.inl (by simpa only [abs_of_nonneg hd] using h)
      · right
        rw [abs_of_neg (lt_of_not_ge hd)] at h
        linarith
    · constructor
      · have ht := offs (0 : Fin C.q)
        rw [g0] at ht
        exact ht
      · have he := rots (0 : Fin C.q)
        rwa [l0, entries_toMatrix, LinearMap.toMatrix_id] at he
    · intro j hj
      let i : Fin C.q := ⟨j,List.mem_range.mp hj⟩
      apply (rigidTest_numeric _ _ _).2
      change ((coefficients v (rotVars i.val) : RMat).transpose * coefficients v (rotVars i.val) = 1) ∧
        ‖numericPoint v (offsetVars i.val)‖^2 ≤ _
      rw [rots i, offs i]
      constructor
      · change (entries (U i).toLinearEquiv.toLinearMap).transpose * entries (U i).toLinearEquiv.toLinearMap = 1
        rw [entries_transpose]
        exact entries_inverse (U i).toLinearEquiv
      · rw [length]
        exact sq_le_sq' (by linarith [norm_nonneg (g i 0), Nat.cast_nonneg (α := ℝ) P.cells.card])
          (C.translations_bounded (e i))
    · intro i k
      obtain ⟨z,small,im⟩ := bounded_column C (e i) k
      refine ⟨z, ?_, ?_⟩
      · rw [length]; exact (small_iff_listed _ _).1 small
      · rw [rots i, basis, entries_column, entries_act, entries_act]
        exact im
  · constructor
    · intro x; rw [basis, entries_act] <;> rfl
    · intro x; rw [inv, entries_act] <;> rfl
    · intro i x
      have tr : coefficients v (Search.tr (rotVars i.val)) = (coefficients v (rotVars i.val) : RMat).transpose := rfl
      rw [inversePlacement, tr, rots i, offs i]
      change matPoint (entries (U i).toLinearEquiv.toLinearMap).transpose (x-g i 0) = (g i).symm x
      rw [entries_transpose, entries_act]
      change (g i).toRealLinearIsometryEquiv.symm (x-g i 0) = _
      rw [IsometryEquiv.toRealLinearIsometryEquiv_symm_apply, sub_add_cancel]

end IsohedralPolycube
