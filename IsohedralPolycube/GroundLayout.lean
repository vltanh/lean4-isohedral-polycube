module
public import IsohedralPolycube.GroundInterpreter
public import IsohedralPolycube.StackTransfer
public import IsohedralPolycube.WordMachine
@[expose] public section
namespace IsohedralPolycube.GroundLayout
open GroundWords GroundInterpreter StackProgram

inductive Field where | pos | neg | den
  deriving DecidableEq
instance : Fintype Field := Fintype.ofList [.pos, .neg, .den] (by intro j; cases j <;> simp)

inductive Glyph where | bit (b : Bool) | sep
  deriving Fintype, DecidableEq
inductive Reg where
  | payload | count | field (j : Field) | bools | word (k : Fin 20) | back | privateBank (r : WordMachine.Reg)
  deriving DecidableEq

instance : Fintype Reg := Fintype.ofList
  ([.payload, .count, .field .pos, .field .neg, .field .den, .bools, .back] ++
    (List.finRange 20).map .word ++ WordMachine.registers.map .privateBank) (by
  intro r
  cases r with
  | field j => cases j <;> simp
  | privateBank r => simp [WordMachine.mem_registers]
  | _ => simp)

def fieldWord (j : Field) (q : Fraction) : Word :=
  match j with | .pos => q.pos | .neg => q.neg | .den => q.den
def bitsOf (w : Word) := w.map Glyph.bit
def pack (j : Field) (xs : List Fraction) := xs.flatMap fun q => bitsOf (fieldWord j q) ++ [.sep]
def levels : ℕ → List Glyph
  | 0 => []
  | n+1 => .bit (decide (0<n)) :: levels n

@[simp] theorem levels_len (n : ℕ) : (levels n).length=n := by
  induction n with | zero => rfl | succ n ih => simp [levels,ih]

def store (s : State) : Stacks Reg Glyph
  | .count => levels s.nums.length | .payload => bitsOf s.payload | .bools => bitsOf s.bools | .field j => pack j s.nums | _ => []

def readBit : Glyph → Option Bool | .bit b => some b | .sep => none
def isBit : Glyph → Bool | .bit _ => true | .sep => false
def scope : Scope WordMachine.Reg Bool Reg Glyph :=
  ⟨Reg.privateBank,(fun | .privateBank r => some r | _ => none),fun _ => rfl,
   fun s r h => by cases s <;> simp_all,Glyph.bit,readBit,fun _ => rfl⟩

theorem field_le (j : Field) (q : Fraction) : (fieldWord j q).length ≤ q.width := by
  cases j <;> simp [fieldWord,Fraction.width]

theorem length_store (s : State) (r : Reg) : (store s r).length ≤ mass s := by
  have rows (j : Field) (qs : List Fraction) :
      (pack j qs).length≤(qs.map (fun q => q.width+1)).sum := by
    induction qs with
    | nil => rfl
    | cons a qs ih =>
      have h := field_le j a
      simp [pack,bitsOf,List.flatMap_cons] at ih ⊢
      omega
  have tally (qs : List Fraction) : qs.length≤(qs.map (fun q => q.width+1)).sum := by
    induction qs with | nil => rfl | cons q qs ih => simp; omega
  have len := tally s.nums
  cases r with
  | field j =>
    have h := rows j s.nums
    simp only [store, mass]
    omega
  | count =>
    simp only [store, levels_len, mass]
    omega
  | payload =>
    simp only [store, bitsOf, List.length_map, mass]
    omega
  | _ => simp [store, bitsOf, mass]

end IsohedralPolycube.GroundLayout
