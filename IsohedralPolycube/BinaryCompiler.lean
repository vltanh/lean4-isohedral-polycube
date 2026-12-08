module

public import IsohedralPolycube.PrefixWriter
public import IsohedralPolycube.TapeComposition

@[expose] public section

namespace IsohedralPolycube

/-- Consume the run of one-bits and the following delimiter of a magnitude code. -/
private def readWidth : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: tail => do
    let (n, rest) ← readWidth tail
    return (n+1, rest)

private theorem readWidth_prefix (n : ℕ) (rest : Word) :
    readWidth (List.replicate n true ++ false::rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, readWidth, ih]

private def magnitude : Word → ℕ
  | [] => 0
  | b :: tail => (if b then 1 else 0) + 2*magnitude tail

/-- Consume exactly the requested payload, leaving the next field untouched. -/
private def readMagnitude : ℕ → Word → Option (ℕ × Word)
  | 0, rest => some (0,rest)
  | _+1, [] => none
  | k+1, b::tail => do
    let (m,rest) ← readMagnitude k tail
    return ((if b then 1 else 0)+2*m, rest)

private theorem readMagnitude_prefix (digits rest : Word) :
    readMagnitude digits.length (digits ++ rest) = some (magnitude digits, rest) := by
  induction digits with
  | nil => rfl
  | cons a digits ih => simp [readMagnitude,magnitude,ih]

private theorem magnitude_bits (n : ℕ) : magnitude (bits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rw [bits, dif_pos rfl]
      rfl
    · have less : n/2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
      rw [bits, dif_neg hz, magnitude, ih _ less]
      by_cases odd : n%2 = 1 <;> simp [odd] <;> omega

def readNatCode (w : Word) : Option (ℕ × Word) := do
  let (n,rest) ← readWidth w
  readMagnitude n rest

theorem readNatCode_prefix (n : ℕ) (rest : Word) :
    readNatCode (natCode n ++ rest) = some (n, rest) := by
  have form : natCode n ++ rest = List.replicate (bits n).length true ++ false::(bits n ++ rest) := by
    simp [natCode, List.append_assoc]
  rw [form]
  simp [readNatCode, readWidth_prefix, readMagnitude_prefix, magnitude_bits]

private def readIntCode : Word → Option (ℤ × Word)
  | [] => none
  | sign::tail => do
    let (n,rest) ← readNatCode tail
    return (if sign then -(n:ℤ) else (n:ℤ),rest)

private theorem readIntCode_prefix (z : ℤ) (rest : Word) :
    readIntCode (intCode z ++ rest) = some (z,rest) := by
  cases z with
  | ofNat n => simp [intCode, readIntCode, readNatCode_prefix]
  | negSucc n => simp [intCode, readIntCode, readNatCode_prefix]

private def voxelWord (z : Z3) : Word := intCode (z 0) ++ intCode (z 1) ++ intCode (z 2)

private def readVoxel (w : Word) : Option (Z3 × Word) := do
  let (x,r₁) ← readIntCode w
  let (y,r₂) ← readIntCode r₁
  let (z,rest) ← readIntCode r₂
  return (![x,y,z],rest)

private theorem readVoxel_prefix (z : Z3) (rest : Word) :
    readVoxel (voxelWord z ++ rest) = some (z, rest) := by
  have eta : (![z 0,z 1,z 2] : Z3) = z := by funext i; fin_cases i <;> rfl
  simp [voxelWord, readVoxel, List.append_assoc, readIntCode_prefix, eta]

private def readVoxelList : ℕ → Word → Option (List Z3 × Word)
  | 0, w => some ([], w)
  | n+1, w => do
    let (a,r₁) ← readVoxel w
    let (s,rest) ← readVoxelList n r₁
    return (a::s, rest)

private theorem readVoxelList_prefix (s : List Z3) (rest : Word) :
    readVoxelList s.length (s.flatMap voxelWord ++ rest) = some (s,rest) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [readVoxelList,List.flatMap_cons,List.append_assoc,readVoxel_prefix,ih]

/-- Parse the count and its complete list, returning the unconsumed suffix.
This statement covers arbitrary signed coordinates and zero-length lists. -/
def readVoxels (w : Word) : Option (List Z3 × Word) := do
  let (n,rest) ← readNatCode w
  readVoxelList n rest

theorem readVoxels_prefix (s : List Z3) (rest : Word) :
    readVoxels (voxelsCode s ++ rest) = some (s, rest) := by
  change readVoxels ((natCode s.length ++ s.flatMap voxelWord) ++ rest) = _
  rw [List.append_assoc]
  simp [readVoxels, readNatCode_prefix, readVoxelList_prefix]

theorem voxelsCode_injective : Function.Injective voxelsCode := by
  intro s t h
  have h' := congrArg readVoxels h
  have read (u : List Z3) : readVoxels (voxelsCode u) = some (u,[]) := by
    simpa using readVoxels_prefix u []
  rw [read,read] at h'
  exact congrArg Prod.fst (Option.some.inj h')

/-- A word-to-word implementation of the reduction. Its input and output are
the very bit strings used by the machine predicates in Recognition. -/
def compileVoxelWord (w : Word) : Option Word := do
  let (s,rest) ← readVoxels w
  if rest.isEmpty then return (PrefixWriter.serialize (Search.sentence s)).2 else none

theorem compileVoxelWord_correct (s : List Z3) :
    compileVoxelWord (voxelsCode s) = some (formulaCode (Search.sentence s)) := by
  have read := readVoxels_prefix s []
  rw [List.append_nil] at read
  simp [compileVoxelWord, read, PrefixWriter.serialize_correct]

/-- The executable word compiler returns an output of polynomial binary size
on every encoded list. -/
theorem compileVoxelWord_output_bound :
    ∃ C : ℕ, ∀ (s : List Z3) (w : Word), compileVoxelWord (voxelsCode s) = some w →
      w.length ≤ C*((voxelsCode s).length+1)^153 := by
  obtain ⟨C,h⟩ := sentence_encoding_polynomial
  refine ⟨C,?_⟩
  intro s w he
  rw [compileVoxelWord_correct] at he
  cases Option.some.inj he
  exact h s

end IsohedralPolycube
