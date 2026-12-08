module
public import IsohedralPolycube.GroundTransfer
@[expose] public section
namespace IsohedralPolycube.GroundKernel
open GroundLayout GroundWords StackProgram

inductive Op where | plus | times | test (eq : Bool)
  deriving Fintype, DecidableEq
def token : Op → NativeSyntax.Token | .plus => .add | .times => .mul | .test b => .atom b
abbrev Words := Fin 20 → Word

def before (a b : Fraction) : Words := fun
  | 0 => a.pos | 1 => a.neg | 2 => a.den | 3 => b.pos | 4 => b.neg | 5 => b.den | _ => []

def after (op : Op) (a b : Fraction) : Words :=
  let result := fun (q : Fraction) (i : Fin 20) =>
    match i with | 6 => q.pos | 7 => q.neg | 8 => q.den | _ => []
  match op with
  | .plus => result (GroundWords.plus a b)
  | .times => result (GroundWords.times a b)
  | .test eq => fun i => if i=6 then [GroundWords.test eq a b] else []

def stage (base : Stacks Reg Glyph) (w : Words) : Stacks Reg Glyph
  | .word j => bitsOf (w j)
  | .back | .privateBank _ => []
  | r => base r

end IsohedralPolycube.GroundKernel
