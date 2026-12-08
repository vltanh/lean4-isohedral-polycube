module

public import IsohedralPolycube.GroundOperands
public import IsohedralPolycube.GroundLiteral
public import IsohedralPolycube.GroundSimple
public import IsohedralPolycube.GroundLoop

@[expose] public section
namespace IsohedralPolycube.GroundDecider
open GroundInterpreter GroundLayout StackProgram StackClock NativeSyntax Search Search.Projection
open Search.Projection.Parametric SymbolSweep

def instruction (t : Token) : Cmd Reg Glyph :=
  match t with
  | .add => GroundOperands.instruction .plus | .mul => GroundOperands.instruction .times
  | .atom b => GroundOperands.instruction (.test b) | .rat => GroundLiteral.read
  | t => GroundSimple.simple t

def K := GroundOperands.C + 180

theorem step_run (t : Token) (s : State) : ∃ n ≤ K*(mass s+1)^2,
    Exec (instruction t) (store s) n (store (step t s)) := by
  have big : GroundOperands.C*(mass s+1)^2 ≤ K*(mass s+1)^2 :=
    Nat.mul_le_mul_right _ (by simp [K])
  have literal : 80*(mass s+1) ≤ K*(mass s+1)^2 := by
    have h : 80 ≤ K := by simp [K]
    have q : mass s + 1 ≤ (mass s + 1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.mul_le_mul h q
  have small : 100 ≤ K*(mass s+1)^2 := by
    have h : 100 ≤ K := by simp [K]
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have simple (v : Token) (g : GroundSimple.simpleTag v=true) :
      ∃ n ≤ K*(mass s+1)^2, Exec (GroundSimple.simple v) (store s) n (store (step v s)) := by
    obtain ⟨n,h,z⟩ := GroundSimple.simple_run v s g
    exact ⟨n,h.trans small,z⟩
  have binary (op : GroundKernel.Op) : ∃ n ≤ K*(mass s+1)^2,
      Exec (GroundOperands.instruction op) (store s) n (store (step (GroundKernel.token op) s)) := by
    obtain ⟨n,h,z⟩ := GroundOperands.run op s
    exact ⟨n,h.trans big,z⟩
  cases t with
  | add => exact binary .plus
  | mul => exact binary .times
  | atom b => exact binary (.test b)
  | rat => obtain ⟨n,h,z⟩ := GroundLiteral.literal_run s; exact ⟨n,h.trans literal,z⟩
  | _ => exact simple _ rfl

def read (h : Heads Reg Glyph) := ((h .bools).bind readBit).getD false

theorem writer : PolynomialWriter (fun f : Formula => encode (form f)) (fun f => [rationalTest f]) :=
  GroundLoop.writer store read (fun b => by cases b <;> rfl) instruction K 2 step_run

theorem ground_writer : PolynomialWriter (fun f : QuantifierFreeFormula => encode (form f.val))
    (fun f => [rationalTest f.val]) := writer.pull Subtype.val

end IsohedralPolycube.GroundDecider
