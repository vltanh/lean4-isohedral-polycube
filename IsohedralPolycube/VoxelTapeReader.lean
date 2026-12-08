module

public import IsohedralPolycube.FieldTapeWriter
public import IsohedralPolycube.GroupRecognition

@[expose] public section

namespace IsohedralPolycube.VoxelTape

open TwoWay

/-- Frame a magnitude by preceding each ordinary binary digit by zero and
terminating with one. The source and destination fields have equal lengths.
In this representation a finite control can locate either end of a field. -/
def digits : Word → Word
  | [] => [true]
  | b::ds => false :: b :: digits ds

def signed (z : ℤ) : Word := decide (z<0) :: digits (bits z.natAbs)

def coordinates (s : List Z3) : List ℤ := s.flatMap fun z => [z 0,z 1,z 2]

/-- Parsed binary count, then the three signed component fields for every
voxel, with a one-copy, explicitly framed bit payload for each magnitude. -/
def records (s : List Z3) : Word :=
  digits (bits s.length) ++ (coordinates s).flatMap signed

private theorem voxel_source (s : List Z3) :
    voxelsCode s = natCode s.length ++ (coordinates s).flatMap intCode := by
  unfold voxelsCode coordinates
  congr 1
  induction s with
  | nil => rfl
  | cons z zs ih => simp [List.flatMap_cons,List.flatMap_append,ih,List.append_assoc]

private inductive Mode where
  | width | delimiter | readDigit | back (b : Bool) | putDigit (b : Bool)
  | sign | rewind | done
  deriving Fintype

private def rule : Rule Mode
  | .width, some true => some (.delimiter,none,true)
  | .width, some false => some (.sign,some true,true)
  | .delimiter, some true => some (.delimiter,some true,true)
  | .delimiter, some false => some (.readDigit,some true,true)
  | .readDigit, some b => some (.back b,some false,false)
  | .back b, some c => some (.back b,some c,false)
  | .back b, none => some (.putDigit b,some false,true)
  | .putDigit b, some _ => some (.width,some b,true)
  | .sign, some b => some (.width,some b,true)
  | .sign, none => some (.rewind,none,false)
  | .rewind, some b => some (.rewind,some b,false)
  | .rewind, none => some (.done,none,true)
  | _,_ => none

private def ones (n : ℕ) : Cells := List.replicate n (some true)

@[simp] private theorem ones_succ (n : ℕ) : ones (n+1) = some true :: ones n := by
  simp [ones,List.replicate_succ]

@[simp] private theorem ones_zero : ones 0 = [] := rfl

/- The delimiter state is specified only on true bits during the unary
scan. Ordinary binary zero signals the first payload cell instead. -/
private theorem headerScan (n : ℕ) (L R : Cells) :
    Steps rule .delimiter (lookR L (ones n ++ R)) n .delimiter (lookR (ones n ++ L) R) := by
  induction n generalizing L with
  | zero => exact .refl _ _
  | succ n ih =>
    have step := Steps.next (p := rule) (s := .delimiter) (t := lookR L (some true::(ones n++R)))
      (s' := .delimiter) (r := true) (c := some true) rfl (ih (some true::L))
    have sn : ones n ++ [some true] = ones (n+1) := by
      simp [ones,List.replicate_add]
    have eq : ones n ++ some true::L = ones (n+1) ++ L := by rw [← sn,List.append_assoc]; rfl
    simpa only [ones_succ,List.cons_append,eq] using step

private theorem backScan (n : ℕ) (b : Bool) (L R : Cells) :
    Steps rule (.back b) (lookL (ones n ++ L) R) n (.back b) (lookL L (ones n ++ R)) := by
  have h := walkL rule (.back b) (fun _ => rfl) (List.replicate n true) L R
  simpa [syms,ones] using h

/-- Given a unary header of positive residual width, pull its next payload
bit forward. The blank marker is restored before entering the next field
iteration, and all cells of the arbitrary suffix are untouched. -/
private theorem pull (n : ℕ) (b : Bool) (L R : Cells) :
    Steps rule .width (lookR L (some true :: (ones n ++ some false :: some b :: R)))
      (2*n+6) .width (lookR (some b :: some false :: L) (ones n ++ some false :: R)) := by
  let S := some false :: some b :: R
  let U := ones n ++ none :: L
  have a : Steps rule .width (lookR L (some true::(ones n++S))) 1 .delimiter
      (lookR (none::L) (ones n++S)) := Steps.one rfl
  have c := headerScan n (none::L) S
  have d : Steps rule .delimiter (lookR U S) 1 .readDigit (lookR (some true::U) (some b::R)) :=
    Steps.one rfl
  have e : Steps rule .readDigit (lookR (some true::U) (some b::R)) 1 (.back b)
      (lookL (some true::U) (some false::R)) := Steps.one rfl
  have f : Steps rule (.back b) (lookL (some true::U) (some false::R)) (n+1) (.back b)
      (lookL (none::L) (some true::(ones n++some false::R))) := by
    simpa [U] using backScan (n+1) b (none::L) (some false::R)
  have g : Steps rule (.back b) (lookL (none::L) (some true::(ones n++some false::R))) 1 (.putDigit b)
      (lookR (some false::L) (some true::(ones n++some false::R))) := Steps.one rfl
  have h : Steps rule (.putDigit b) (lookR (some false::L) (some true::(ones n++some false::R))) 1 .width
      (lookR (some b::some false::L) (ones n++some false::R)) := Steps.one rfl
  convert (((((a.append c).append d).append e).append f).append g).append h using 1 <;> omega

private def packed (ds : Word) := List.replicate ds.length true ++ false :: ds
private def fieldClock (n : ℕ) := n^2+5*n+1

private theorem frame (ds : Word) (L R : Cells) :
    Steps rule .width (lookR L (syms (packed ds) ++ R)) (fieldClock ds.length) .sign
      (lookR ((syms (digits ds)).reverse ++ L) R) := by
  induction ds generalizing L with
  | nil => exact Steps.one rfl
  | cons b ds ih =>
    have a := pull ds.length b L (syms ds ++ R)
    have eq : syms (packed ds) ++ R = ones ds.length ++ some false :: (syms ds ++ R) := by
      simp [packed,syms,ones,List.append_assoc]
    have bstep := ih (some b::some false::L)
    rw [eq] at bstep
    have h := a.append bstep
    convert h using 1 <;>
      simp [packed,digits,syms,ones,fieldClock,List.replicate_succ,List.reverse_cons,
        List.append_assoc] <;> ring

private theorem signedFrame (z : ℤ) (L R : Cells) :
    Steps rule .sign (lookR L (syms (intCode z) ++ R)) (1 + fieldClock (bits z.natAbs).length) .sign
      (lookR ((syms (signed z)).reverse ++ L) R) := by
  let b := decide (z<0)
  let ds := bits z.natAbs
  have a : Steps rule .sign (lookR L (some b :: (syms (packed ds) ++ R))) 1 .width
      (lookR (some b::L) (syms (packed ds) ++ R)) := Steps.one rfl
  simpa [signed,intCode,natCode,packed,b,ds,List.reverse_cons,List.append_assoc] using
    a.append (frame ds (some b::L) R)

private def intClock (zs : List ℤ) := (zs.map fun z => 1+fieldClock (bits z.natAbs).length).sum

private theorem allSigned (zs : List ℤ) (L R : Cells) :
    Steps rule .sign (lookR L (syms (zs.flatMap intCode) ++ R)) (intClock zs) .sign
      (lookR ((syms (zs.flatMap signed)).reverse ++ L) R) := by
  induction zs generalizing L with
  | nil => exact .refl _ _
  | cons z zs ih =>
    have a := signedFrame z L (syms (zs.flatMap intCode) ++ R)
    have b := ih ((syms (signed z)).reverse ++ L)
    simpa [intClock,List.flatMap_cons,List.reverse_append,List.append_assoc] using a.append b

private theorem lenDigits (ds : Word) : (digits ds).length = 2*ds.length+1 := by
  induction ds with
  | nil => rfl
  | cons b ds ih => simp [digits,ih]; omega

private theorem sameSigned (z : ℤ) : (signed z).length = (intCode z).length := by
  simp [signed,intCode,natCode,lenDigits]; omega

private theorem sameList (zs : List ℤ) : (zs.flatMap signed).length = (zs.flatMap intCode).length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [List.flatMap_cons,sameSigned,ih]

theorem records_length (s : List Z3) : (records s).length = (voxelsCode s).length := by
  rw [voxel_source]
  simp [records,natCode,sameList,lenDigits]; omega

private def budget (l : ℕ) := l^2+3*l
private theorem add_budget (a b : ℕ) : budget a + budget b ≤ budget (a+b) := by
  dsimp [budget]; nlinarith [Nat.zero_le (a*b)]

private theorem header_budget (n : ℕ) : fieldClock (bits n).length ≤ budget (natCode n).length := by
  simp [natCode,fieldClock,budget]
  nlinarith [Nat.zero_le ((bits n).length^2)]

private theorem signed_budget (z : ℤ) : 1+fieldClock (bits z.natAbs).length ≤ budget (intCode z).length := by
  simp [intCode,natCode,fieldClock,budget]
  nlinarith [Nat.zero_le ((bits z.natAbs).length^2)]

private theorem list_budget (zs : List ℤ) : intClock zs ≤ budget (zs.flatMap intCode).length := by
  induction zs with
  | nil => simp [intClock,budget]
  | cons z zs ih =>
    have e := (Nat.add_le_add (signed_budget z) ih).trans (add_budget _ _)
    simpa [intClock,List.flatMap_cons] using e

private theorem rewind (w : Word) :
    Steps rule .sign (lookR ((syms w).reverse ++ [none]) [none]) (w.length+2) .done
      (lookR [none] (syms w ++ [none])) := by
  have a : Steps rule .sign (lookR ((syms w).reverse ++ [none]) [none]) 1 .rewind
      (lookL ((syms w).reverse ++ [none]) [none]) := Steps.one rfl
  have b : Steps rule .rewind (lookL ((syms w).reverse ++ [none]) [none]) w.length .rewind
      (lookL [none] (syms w ++ [none])) := by
    simpa using walkL rule .rewind (fun _ => rfl) w.reverse [none] [none]
  have c : Steps rule .rewind (lookL [none] (syms w ++ [none])) 1 .done
      (lookR [none] (syms w ++ [none])) := Steps.one rfl
  convert (a.append b).append c using 1 <;> omega

/-- Parse the original voxel word in place on the binary tape, retaining
the sign and every coordinate bit. Its final head is the first field bit. -/
theorem records_writer_quadratic :
    ∃ m : Machine, ∀ s : List Z3, ∃ k t, k ≤ 5*((voxelsCode s).length+1)^2 ∧
      m.Writes 0 (.input (voxelsCode s)) k t ∧ t.Agrees (.input (records s)) := by
  classical
  refine ⟨concrete rule .width,fun s => ?_⟩
  let zs := coordinates s
  let first := digits (bits s.length)
  have a := frame (bits s.length) [none] (syms (zs.flatMap intCode) ++ [none])
  have b := allSigned zs ((syms first).reverse ++ [none]) [none]
  have h : Steps rule .width (lookR [none] (syms (voxelsCode s) ++ [none]))
      (fieldClock (bits s.length).length + intClock zs) .sign
      (lookR ((syms (records s)).reverse ++ [none]) [none]) := by
    simpa [voxel_source,records,first,zs,natCode,packed,List.reverse_append,List.append_assoc] using a.append b
  have all := h.append (rewind (records s))
  have ini := padded_input (voxelsCode s) 0
  have back : (.input (voxelsCode s) : Tape).Agrees (lookR [none] (syms (voxelsCode s) ++ [none])) :=
    ⟨fun i => (ini.leftEq i).symm,ini.readEq.symm,fun i => (ini.rightEq i).symm⟩
  obtain ⟨t,hw,ha⟩ := lower rule .width all rfl 0 rfl _ back
  have res := padded_input (records s) 0
  refine ⟨_,t,?_,hw,fun i => (ha.leftEq i).trans (res.leftEq i),ha.readEq.trans res.readEq,
    fun i => (ha.rightEq i).trans (res.rightEq i)⟩
  have bound := (Nat.add_le_add (header_budget s.length) (list_budget zs)).trans (add_budget _ _)
  have eq : (voxelsCode s).length = (natCode s.length).length + (zs.flatMap intCode).length := by
    rw [voxel_source,List.length_append]
  rw [← eq] at bound
  rw [records_length]
  dsimp [budget] at bound
  nlinarith [Nat.zero_le ((voxelsCode s).length^2)]

theorem records_writer : PolynomialWriter voxelsCode records := by
  obtain ⟨m,h⟩ := records_writer_quadratic
  exact ⟨m,5,2,h⟩

/-- Once the polynomial middle pass produces formula events from parsed
coordinate records, both outer passes are actual single-tape machines. -/
theorem compilerBound_of_record_tree_writer (middle : PolynomialWriter records
    (fun s => FieldTape.treeTape (Search.sentence s))) : CompilerBound := by
  intro bounds test dec
  have serial : PolynomialWriter (fun f : BoundedFormula => FieldTape.treeTape f.val)
      (fun f : BoundedFormula => formulaCode f.val) := by
    obtain ⟨m,C,d,h⟩ := FieldTape.formula_writer
    exact ⟨m,C,d,fun f => h f.val⟩
  have eventDecision := binaryPolytime_precompose (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun f : BoundedFormula => formulaCode f.val) id test serial dec
  have recordDecision := binaryPolytime_precompose records (fun f : BoundedFormula => FieldTape.treeTape f.val)
    (fun s => ⟨Search.sentence s,bounds s⟩) test middle eventDecision
  exact binaryPolytime_precompose voxelsCode records id _ records_writer recordDecision

end IsohedralPolycube.VoxelTape

namespace IsohedralPolycube

/-- The input parser and syntax encoder are native binary one-tape machines.
The middle pass supplies the formula events computed from the parsed records. -/
theorem polynomialRecognition_of_record_tree_writer_and_decision (decision : BoundedRealDecision)
    (middle : PolynomialWriter VoxelTape.records (fun s => FieldTape.treeTape (Search.sentence s))) :
    PolynomialIsohedralRecognition :=
  polynomialRecognition_of_extraction frameExtraction decision
    (VoxelTape.compilerBound_of_record_tree_writer middle)

end IsohedralPolycube
