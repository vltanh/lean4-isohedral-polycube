module

public import IsohedralPolycube.TemplateAlgebra
public import IsohedralPolycube.SymbolicCompiler

@[expose] public section

namespace IsohedralPolycube.TemplateInput

open SymbolSweep TemplateProgram VoxelTape

/-- The first two sentinel cells are available to template concatenation.
A row carries its source sign and digits, and a fixed block of marks for
each lattice-coordinate loop. -/
inductive Token where
  | left | right | countBit (b : Bool) | row | mark
  | sign (j : Axis) (b : Bool) | digit (j : Axis) (b : Bool)
  deriving Fintype, DecidableEq

def coord (j : Axis) (z : ℤ) : List Token :=
  .sign j (decide (z<0)) :: (bits z.natAbs).map (.digit j)

opaque rowMarks : {xs : List Token // xs = List.replicate 200000 Token.mark} :=
  ⟨_, rfl⟩

theorem rowMarks_eq : rowMarks.val = List.replicate 200000 Token.mark := rowMarks.property

def voxel (z : Z3) : List Token :=
  .row :: rowMarks.val ++ coord 0 (z 0) ++ coord 1 (z 1) ++ coord 2 (z 2)

def source (s : List Z3) : List Token :=
  .left :: .right :: (bits s.length).map .countBit ++ s.flatMap voxel

theorem sentinels (s : List Z3) : 2 ≤ (source s).length := by simp [source]

private inductive Mode where
  | countTag | countVal | sign (j : Axis) | tag (j : Axis) | val (j : Axis)
  deriving Fintype

private def nextAxis (j : Axis) : Axis := if j=0 then 1 else if j=1 then 2 else 0

private def push (j : Axis) (b : Bool) : List Token :=
  if j=0 then .row :: rowMarks.val ++ [.sign j b] else [.sign j b]

private def step : Mode → Bool → Mode × List Token
  | .countTag,false => (.countVal,[])
  | .countTag,true => (.sign 0,[])
  | .countVal,b => (.countTag,[.countBit b])
  | .sign j,b => (.tag j,push j b)
  | .tag j,false => (.val j,[])
  | .tag j,true => (.sign (nextAxis j),[])
  | .val j,b => (.tag j,[.digit j b])

private theorem counted (w rest : Word) :
    mapState step .countTag (digits w ++ rest) = w.map .countBit ++ mapState step (.sign 0) rest := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [digits,mapState,step,ih]

private theorem magnitude (j : Axis) (w rest : Word) :
    mapState step (.tag j) (digits w ++ rest) =
      w.map (.digit j) ++ mapState step (.sign (nextAxis j)) rest := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [digits,mapState,step,ih]

private theorem signed_field (j : Axis) (z : ℤ) (r : Word) :
    mapState step (.sign j) (signed z ++ r) =
      push j (decide (z<0)) ++ (bits z.natAbs).map (.digit j) ++ mapState step (.sign (nextAxis j)) r := by
  simp [signed,mapState,step,magnitude,List.append_assoc]

private theorem all_rows (xs : List Z3) :
    mapState step (.sign 0) ((coordinates xs).flatMap signed) = xs.flatMap voxel := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have eq : (coordinates (z::xs)).flatMap signed =
        signed (z 0) ++ signed (z 1) ++ signed (z 2) ++ (coordinates xs).flatMap signed := by
      simp [coordinates, List.flatMap_cons, List.append_assoc]
    simp only [eq, List.append_assoc, signed_field, show nextAxis (nextAxis (nextAxis 0)) = 0 from rfl, ih]
    simp only [show nextAxis 0 = 1 from rfl, show nextAxis 1 = 2 from rfl, voxel, coord, push,
      List.flatMap_cons, ite_true, ite_eq_right (by decide : (1 : Axis) ≠ 0),
      ite_eq_right (by decide : (2 : Axis) ≠ 0)]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

private noncomputable def out (xs : List Token) := encode (xs.map some)

private noncomputable def burst : Mode → Bool → Mode × Word :=
  fun q b => ((step q b).1,out (step q b).2)

private noncomputable def K := Finset.univ.sup (fun x : Mode × Bool => (burst x.1 x.2).2.length)

private noncomputable def binary : FiniteSweep.Program Mode K := fun q b =>
  ((burst q b).1,⟨(burst q b).2,Finset.le_sup
    (f := fun x : Mode × Bool => (burst x.1 x.2).2.length) (Finset.mem_univ (q,b))⟩)

private theorem binary_eval (xs : Word) (q : Mode) :
    FiniteSweep.eval binary q xs = out (mapState step q xs) := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
    simp [FiniteSweep.eval,binary,burst,mapState,out,encode,List.map_append,List.flatMap_append,ih]

/-- A single native writer adds both sentinels and all unary shift marks
while preserving the order of every unbounded coordinate payload. -/
theorem source_writer : PolynomialWriter VoxelTape.records
    (fun s => encode (BlockLoops.frame (source s))) := by
  have first : PolynomialWriter records (fun s =>
      out ((bits s.length).map Token.countBit ++ s.flatMap voxel)) := by
    obtain ⟨m,C,d,h⟩ := FiniteSweep.writer binary .countTag
    refine ⟨m,C,d,fun s => ?_⟩
    simpa only [id_eq,binary_eval,records,counted,all_rows] using h (records s)
  let pre := glyph (none : Option Token) ++ glyph (some Token.left) ++ glyph (some Token.right)
  have h := first.comp ((TapeFraming.prefix_writer pre).pull
    (fun s : List Z3 => out ((bits s.length).map Token.countBit ++ s.flatMap voxel)))
  simpa [pre,source,BlockLoops.frame,out,encode,List.flatMap_cons,List.append_assoc] using h

theorem input_writer : PolynomialWriter voxelsCode (fun s => encode (BlockLoops.frame (source s))) :=
  VoxelTape.records_writer.comp source_writer

end IsohedralPolycube.TemplateInput
