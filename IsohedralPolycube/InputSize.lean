module

public import IsohedralPolycube.Recognition
public import IsohedralPolycube.FormulaSize

@[expose] public section

namespace IsohedralPolycube

/-- The total number of magnitude digits across all three signed voxel coordinates. -/
def coordinateDigits (s : List Z3) : ℕ :=
  (s.map fun z => (bits (z 0).natAbs).length + (bits (z 1).natAbs).length +
    (bits (z 2).natAbs).length).sum

private theorem natCode_length (n : ℕ) : (natCode n).length = 1 + 2*(bits n).length := by
  simp [natCode]
  <;> omega

private theorem intCode_length (z : ℤ) :
    (intCode z).length = 2 + 2*(bits z.natAbs).length := by
  simp [intCode,natCode_length]
  <;> omega

/-- Exact length of the self-delimiting input code: two bits per coordinate
before its doubled magnitude length, plus the code for the number of cells. -/
theorem voxelsCode_length (s : List Z3) : (voxelsCode s).length =
    1 + 2*(bits s.length).length + 6*s.length + 2*coordinateDigits s := by
  have body : (s.flatMap (fun z =>
      intCode (z 0) ++ intCode (z 1) ++ intCode (z 2))).length =
      6*s.length + 2*coordinateDigits s := by
    induction s with
    | nil => simp [coordinateDigits]
    | cons a s ih =>
      simp only [List.flatMap_cons, List.length_append, intCode_length, List.length_cons,
        coordinateDigits, List.map_cons, List.sum_cons] at *
      omega
  unfold voxelsCode
  rw [List.length_append, natCode_length, body]
  omega

/-- The binary input grows at least linearly with the number of listed voxels,
irrespective of coordinate magnitudes or repetitions. -/
theorem voxel_count_le_bits (s : List Z3) : 6*s.length + 1 ≤ (voxelsCode s).length := by
  rw [voxelsCode_length]
  omega

/-- The number of atomic constraints in the real formula is bounded by an
explicit polynomial of degree four in the actual binary input length. -/
theorem sentence_atoms_le_input_bits (s : List Z3) :
    (Search.sentence s).atoms ≤ 48*Search.atomBudget (voxelsCode s).length
      ((400000*(voxelsCode s).length+1)^3) 48 := by
  have h := voxel_count_le_bits s
  have hn : s.length ≤ (voxelsCode s).length := by omega
  apply (Search.sentence_atom_bounds s).2.trans
  unfold Search.atomBudget
  gcongr <;> exact hn

end IsohedralPolycube
