module
public import IsohedralPolycube.EncodedSize

public import IsohedralPolycube.CoefficientTable
public import IsohedralPolycube.CarryTape
public import IsohedralPolycube.CentroidBanks

@[expose] public section

namespace IsohedralPolycube.RecordCompiler

open VoxelTape CoefficientTable

abbrev Reader (A : Type) := Word → Option (A × Word)

def readNat : Reader ℕ
  | true::rest => some (0,rest)
  | false::b::xs => do
    let (n,rest) ← readNat xs
    return (CarryTape.digit b + 2*n,rest)
  | _ => none

private theorem readDigits (w suffix : Word) :
    readNat (digits w ++ suffix) = some (CarryTape.value w,suffix) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [digits,readNat,CarryTape.value,ih]

theorem readNat_prefix (n : ℕ) (suffix : Word) :
    readNat (digits (bits n) ++ suffix) = some (n,suffix) := by
  rw [readDigits,CarryTape.bits_value]

def readInt : Reader ℤ
  | [] => none
  | b::xs => do
    let (n,rest) ← readNat xs
    return (if b then -(n:ℤ) else (n:ℤ),rest)

private theorem readInt_prefix (z : ℤ) (suffix : Word) :
    readInt (signed z ++ suffix) = some (z,suffix) := by
  cases z <;> simp [signed, readInt, readNat_prefix]
  omega

def triple {A : Type} (code : A → Word) (r : Axis → A) : Word :=
  code (r 0) ++ code (r 1) ++ code (r 2)

def readTriple {A : Type} (read : Reader A) : Reader (Axis → A) := fun w => do
  let (x,u) ← read w
  let (y,v) ← read u
  let (z,rest) ← read v
  return (![x,y,z],rest)

private theorem readTriple_prefix {A : Type} (code : A → Word) (read : Reader A)
    (h : ∀ a suffix, read (code a ++ suffix) = some (a,suffix))
    (r : Axis → A) (suffix : Word) :
    readTriple read (triple code r ++ suffix) = some (r,suffix) := by
  have eta : (![r 0,r 1,r 2] : Axis → A) = r := by funext i; fin_cases i <;> rfl
  simp [readTriple,triple,List.append_assoc,h,eta]

def readMany {A : Type} (read : Reader A) : ℕ → Reader (List A)
  | 0,w => some ([],w)
  | n+1,w => do
    let (x,u) ← read w
    let (xs,rest) ← readMany read n u
    return (x::xs,rest)

private theorem readMany_prefix {A : Type} (read : Reader A) (code : A → Word)
    (h : ∀ x suffix, read (code x ++ suffix) = some (x,suffix))
    (xs : List A) (suffix : Word) :
    readMany read xs.length (xs.flatMap code ++ suffix) = some (xs,suffix) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readMany,List.flatMap_cons,List.append_assoc,h,ih]

def counted {A : Type} (read : Reader A) : Reader (List A) := fun w => do
  let (n,u) ← readNat w
  readMany read n u

def readRecords := counted (readTriple readInt)

theorem readRecords_prefix (s : List Z3) (suffix : Word) :
    readRecords (records s ++ suffix) = some (s,suffix) := by
  have tr (xs : List Z3) : (coordinates xs).flatMap signed = xs.flatMap (triple signed) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simpa [coordinates,triple,List.flatMap_cons,List.flatMap_append,List.append_assoc] using
        congrArg (fun y => signed (x 0) ++ signed (x 1) ++ signed (x 2) ++ y) ih
  simp [readRecords,counted,records,List.append_assoc,tr,readNat_prefix,
    readMany_prefix _ _ (readTriple_prefix signed readInt readInt_prefix)]

def field (p : ℤ × ℕ) : Word := signed p.1 ++ digits (bits p.2)

def readField : Reader (ℤ × ℕ) := fun w => do
  let (a,u) ← readInt w
  let (b,rest) ← readNat u
  return ((a,b),rest)

private theorem readField_prefix (p : ℤ × ℕ) (suffix : Word) :
    readField (field p ++ suffix) = some (p,suffix) := by
  simp [readField,field,List.append_assoc,readInt_prefix,readNat_prefix]

def readTable := counted (readTriple readField)

theorem readTable_prefix (t : Table) (suffix : Word) :
    readTable (tableWord t ++ suffix) = some (t,suffix) := by
  have row : rowWord = triple field := by
    funext r
    simp [rowWord,triple,field,Search.axes,List.flatMap_cons,List.append_assoc]
  simp [readTable,counted,tableWord,List.append_assoc,row,readNat_prefix,
    readMany_prefix _ _ (readTriple_prefix field readField readField_prefix)]

/-- The full middle pass as two executable functions on actual binary words.
Both reject trailing input. Their polynomial single-tape realization is
tracked separately from their evaluation and output-size theorems. -/
def prepare (w : Word) : Option Word := do
  let (s,rest) ← readRecords w
  if rest.isEmpty then return tableWord (table s) else none

def expand (w : Word) : Option Word := do
  let (t,rest) ← readTable w
  if rest.isEmpty then return FieldTape.treeTape (instantiate t) else none

theorem prepare_correct (s : List Z3) : prepare (records s) = some (tableWord (table s)) := by
  have h := readRecords_prefix s []
  rw [List.append_nil] at h
  simp [prepare,h]

theorem expand_correct (t : Table) : expand (tableWord t) = some (FieldTape.treeTape (instantiate t)) := by
  have h := readTable_prefix t []
  rw [List.append_nil] at h
  simp [expand,h]

theorem generate_correct (s : List Z3) :
    (prepare (records s)).bind expand = some (FieldTape.treeTape (Search.sentence s)) := by
  simp [prepare_correct,expand_correct,instantiate_correct]

theorem generate_output_bound : ∃ C : ℕ, ∀ s : List Z3,
    (FieldTape.treeTape (instantiate (table s))).length ≤ C*((records s).length+1)^153 := by
  obtain ⟨C,h⟩ := sentence_encoding_polynomial
  refine ⟨4*C,fun s => ?_⟩
  rw [instantiate_correct,records_length,Nat.mul_assoc]
  exact (FieldTape.treeTape_length _).trans (Nat.mul_le_mul_left 4 (h s))

end IsohedralPolycube.RecordCompiler
