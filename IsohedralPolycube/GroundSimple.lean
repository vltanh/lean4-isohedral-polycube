module

public import IsohedralPolycube.GroundLayout

@[expose] public section
namespace IsohedralPolycube.GroundSimple
open GroundInterpreter GroundWords GroundLayout NativeSyntax StackClock StackProgram

def simpleTag : Token → Bool
  | .rat | .add | .mul | .atom _ => false
  | _ => true

private def one (r : Reg) (f : Option Glyph → Edit Glyph) : Cmd Reg Glyph :=
  .edit fun h j => if j=r then f (h r) else ⟨false,[]⟩

private def bitView (w : Word) := (bitsOf w).head?

private theorem boolEdit (f : Option Glyph → Edit Glyph) (s : State) (w : Word)
    (h : (f (bitView s.bools)).apply (bitsOf s.bools)=bitsOf w) :
    Exec (one .bools f) (store s) 1 (store {s with bools:=w}) := by
  have out : change (fun j => if j=.bools then f (heads (store s) .bools) else ⟨false,[]⟩) (store s)
      =store {s with bools:=w} := by
    funext r
    cases r <;> first | exact h | rfl
  rw [← out]
  exact Exec.edit _ _

private def inc (h : Heads Reg Glyph) : Edits Reg Glyph
  | .count => ⟨false,[.bit (h .count).isSome]⟩
  | .field j => ⟨false,bitsOf (fieldWord j (atom 0)) ++ [.sep]⟩
  | _ => ⟨false,[]⟩

private theorem inc_run (s : State) :
    Exec (.edit inc) (store s) 1 (store {s with nums:=atom 0::s.nums}) := by
  have h (n : ℕ) : (levels n).head?.isSome=decide (0<n) := by cases n <;> rfl
  have out : change (inc (heads (store s))) (store s)=store {s with nums:=atom 0::s.nums} := by
    funext r
    cases r <;> simp [change,heads,store,inc,levels,pack,Edit.apply,h,List.append_assoc]
  rw [← out]
  exact Exec.edit inc (store s)

private def popBool := one .bools (fun _ => ⟨true,[]⟩)
private def combine (f : Bool → Bool → Bool) (x : Bool) := one .bools (fun h =>
  match h with
  | some (.bit y) => ⟨true,[.bit (f x y)]⟩
  | _ => ⟨false,[.bit x]⟩)
private def body (f : Bool → Bool → Bool) (x : Bool) := Cmd.seq popBool (combine f x)
private def testEmpty (h : Heads Reg Glyph) := (h .bools).isNone
private def testTrue (h : Heads Reg Glyph) := decide (h .bools=some (.bit true))
private def both (f : Bool → Bool → Bool) : Cmd Reg Glyph :=
  .when testEmpty .skip (.when testTrue (body f true) (body f false))

private theorem body_run (f : Bool → Bool → Bool) (x : Bool) (tail : Word) (s : State) :
    Exec (body f x) (store {s with bools:=x::tail}) 3 (store {s with bools:=bin f (x::tail)}) := by
  have pop : Exec popBool (store {s with bools:=x::tail}) 1 (store {s with bools:=tail}) :=
    boolEdit _ _ _ rfl
  have comb : Exec (combine f x) (store {s with bools:=tail}) 1 (store {s with bools:=bin f (x::tail)}) := by
    apply boolEdit
    cases tail <;> rfl
  exact Exec.seq pop comb

private theorem both_run (f : Bool → Bool → Bool) (s : State) :
    ∃ n≤100, Exec (both f) (store s) n (store {s with bools:=bin f s.bools}) := by
  rcases s with ⟨p,ns,bs⟩
  cases bs with
  | nil => exact ⟨1,by decide,.whenTrue rfl (.skip _)⟩
  | cons x tail =>
    cases x with
    | false => exact ⟨5,by decide,.whenFalse rfl (.whenFalse rfl (body_run f false tail ⟨p,ns,[]⟩))⟩
    | true => exact ⟨5,by decide,.whenFalse rfl (.whenTrue rfl (body_run f true tail ⟨p,ns,[]⟩))⟩

private def flip (h : Option Glyph) : Edit Glyph :=
  match h with | some (.bit x) => ⟨true,[.bit (!x)]⟩ | _ => ⟨false,[]⟩

@[no_expose] def simple : Token → Cmd Reg Glyph
  | .bit b => one .payload (fun _ => ⟨false,[.bit b]⟩)
  | .var _ => .edit inc
  | .bot => one .bools (fun _ => ⟨false,[.bit false]⟩)
  | .neg => one .bools flip
  | .conj => both (· && ·)
  | .disj => both (· || ·)
  | .ex _ => one .bools (fun _ => ⟨true,[.bit false]⟩)
  | _ => .skip

theorem simple_run (t : Token) (s : State) (ok : simpleTag t=true) :
    ∃ n≤100, Exec (simple t) (store s) n (store (step t s)) := by
  cases t with
  | rat | add | mul | atom => simp [simpleTag] at ok
  | pad | zero | between | endAtom | endEx => exact ⟨0,by decide,.skip _⟩
  | var => exact ⟨1,by decide,inc_run s⟩
  | conj => exact both_run _ _
  | disj => exact both_run _ _
  | bot =>
    exact ⟨1, by decide, boolEdit (fun _ => ⟨false, [.bit false]⟩) s (false :: s.bools) rfl⟩
  | ex i =>
    exact ⟨1, by decide, boolEdit (fun _ => ⟨true, [.bit false]⟩) s (false :: s.bools.tail)
      (by cases s.bools <;> rfl)⟩
  | neg =>
    rcases s with ⟨p,ns,bs⟩
    cases bs with
    | nil => exact ⟨1,by decide,boolEdit flip ⟨p,ns,[]⟩ [] rfl⟩
    | cons x xs => exact ⟨1,by decide,boolEdit flip ⟨p,ns,x::xs⟩ ((!x)::xs) rfl⟩
  | bit b =>
    let f := fun (_ : Option Glyph) => (⟨false,[.bit b]⟩ : Edit Glyph)
    have out : change (fun j => if j=.payload then f (heads (store s) .payload) else ⟨false,[]⟩)
        (store s)=store (step (.bit b) s) := by
      funext r; cases r <;> rfl
    refine ⟨1,by decide,?_⟩
    rw [← out]
    exact Exec.edit _ _

end IsohedralPolycube.GroundSimple
