module
public import IsohedralPolycube.StackProgram
@[expose] public section
namespace IsohedralPolycube.StackProgram
open StackClock

/-- A private bank can be reused as a subroutine on a larger stack alphabet.
Unselected registers are preserved by every internal transition. -/
structure Scope (R A S B : Type) where
  reg : R → S
  fromReg : S → Option R
  reg_ok : ∀r, fromReg (reg r)=some r
  reg_inv : ∀s r, fromReg s=some r → reg r=s
  glyph : A → B
  fromGlyph : B → Option A
  glyph_ok : ∀a, fromGlyph (glyph a)=some a

def Scope.install (u : Scope R A S B) (inside : Stacks R A) (outside : Stacks S B) : Stacks S B :=
  fun s => match u.fromReg s with | some r => (inside r).map u.glyph | none => outside s

def Scope.read (u : Scope R A S B) (h : Heads S B) : Heads R A :=
  fun r => (h (u.reg r)).bind u.fromGlyph

def Scope.write (u : Scope R A S B) (e : Edits R A) : Edits S B := fun s =>
  match u.fromReg s with | some r => ⟨(e r).pop,(e r).put.map u.glyph⟩ | none => ⟨false,[]⟩

theorem Scope.read_ok (u : Scope R A S B) (i : Stacks R A) (o : Stacks S B) :
    u.read (heads (u.install i o))=heads i := by
  funext r
  cases h : i r <;> simp [Scope.read,heads,Scope.install,u.reg_ok,h,u.glyph_ok]

theorem Scope.write_ok (u : Scope R A S B) (e : Edits R A) (i : Stacks R A) (o : Stacks S B) :
    change (u.write e) (u.install i o)=u.install (change e i) o := by
  funext s
  cases eq : u.fromReg s with
  | none => simp [Scope.install,change,Scope.write,eq,Edit.apply]
  | some r => cases p : (e r).pop <;> cases h : i r <;>
      simp [Scope.install,change,Scope.write,eq,Edit.apply,p,h,List.map_append]

def Scope.lift (u : Scope R A S B) : Cmd R A → Cmd S B
  | .skip => .skip
  | .edit e => .edit fun h => u.write (e (u.read h))
  | .seq p q => .seq (u.lift p) (u.lift q)
  | .when g p q => .when (g ∘ u.read) (u.lift p) (u.lift q)
  | .loop g p => .loop (g ∘ u.read) (u.lift p)

theorem Scope.run (u : Scope R A S B) {p : Cmd R A} {s n t} (h : Exec p s n t) (o : Stacks S B) :
    Exec (u.lift p) (u.install s o) n (u.install t o) := by
  induction h with
  | skip => exact .skip _
  | edit e s =>
    simpa only [Scope.lift, u.read_ok, u.write_ok] using
      (Exec.edit (fun h => u.write (e (u.read h))) (u.install s o))
  | seq _ _ a b => exact .seq a b
  | whenTrue eq _ ih => exact .whenTrue (by simpa only [Function.comp_apply,u.read_ok] using eq) ih
  | whenFalse eq _ ih => exact .whenFalse (by simpa only [Function.comp_apply,u.read_ok] using eq) ih
  | loopFalse eq => exact .loopFalse (by simpa only [Function.comp_apply,u.read_ok] using eq)
  | loopTrue eq _ _ a b => exact .loopTrue (by simpa only [Function.comp_apply,u.read_ok] using eq) a b

end IsohedralPolycube.StackProgram
