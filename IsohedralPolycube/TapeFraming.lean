module

public import IsohedralPolycube.SweepMachine

@[expose] public section

namespace IsohedralPolycube

theorem PolynomialWriter.pull {A B : Type} {f g : A → Word}
    (h : PolynomialWriter f g) (u : B → A) : PolynomialWriter (fun b => f (u b)) (fun b => g (u b)) := by
  obtain ⟨m,C,d,h⟩ := h
  exact ⟨m,C,d,fun b => h (u b)⟩

namespace BlockLoops

/-- A separate boundary token permits empty blocks and repeated symbols. -/
def frame {A : Type} (xs : List A) : List (Option A) := none :: xs.map some

def frames {A : Type} (xs : List (List A)) : List (Option A) := xs.flatMap frame

end BlockLoops

namespace TapeFraming

open TwoWay

private inductive Mode where | left | place | back | done
  deriving DecidableEq

private instance : Fintype Mode :=
  ⟨{.left, .place, .back, .done}, by intro state; cases state <;> simp⟩

private def rule (b : Bool) : Rule Mode
  | .left,x => some (.place,x,false)
  | .place,_ => some (.back,some b,false)
  | .back,_ => some (.done,none,true)
  | .done,_ => none

theorem cons_writer (b : Bool) : PolynomialWriter (id : Word → Word) (List.cons b) := by
  classical
  refine ⟨concrete (rule b) .left,3,0,fun xs => ?_⟩
  let t := Tape.input xs
  let a := t.move t.here false
  let v := a.move (some b) false
  let out := v.move none true
  have path : Steps (rule b) .left t 3 .done out :=
    .next rfl (.next rfl (.next rfl (.refl _ _)))
  have same : t.Agrees t := ⟨fun _ => rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,hz,eq⟩ := lower (rule b) .left path rfl 0 rfl t same
  have ok : out.Agrees (.input (b::xs)) := by
    constructor
    · intro i
      cases i <;> simp [out,v,a,t,Tape.move,Tape.input]
    · rfl
    · intro i
      cases xs with
      | nil => cases i <;> rfl
      | cons x xs => rfl
  exact ⟨3,z,by simp,hz,fun i => (eq.leftEq i).trans (ok.leftEq i),eq.readEq.trans ok.readEq,
    fun i => (eq.rightEq i).trans (ok.rightEq i)⟩

private theorem id_writer : PolynomialWriter (id : Word → Word) id := by
  let m : Machine := ⟨0,fun _ _ => .halt true⟩
  refine ⟨m,0,0,fun w => ⟨0,Tape.input w,by simp,.stop rfl,fun _ => rfl,rfl,fun _ => rfl⟩⟩

theorem prefix_writer (u : Word) : PolynomialWriter (id : Word → Word) (fun w => u++w) := by
  induction u with
  | nil => exact id_writer
  | cons b us ih => exact ih.comp ((cons_writer b).pull fun w : Word => us++w)

theorem suffix_writer (u : Word) : PolynomialWriter (id : Word → Word) (fun w => w++u) := by
  have rev := SweepMachine.reverse_writer
  have p := (prefix_writer u.reverse).pull (fun w : Word => w.reverse)
  have h := rev.pull (fun w : Word => u.reverse++w.reverse)
  simpa using (rev.comp p).comp h

theorem frame_writer (left right : Word) :
    PolynomialWriter (id : Word → Word) (fun xs => left++xs++right) :=
  (prefix_writer left).comp ((suffix_writer right).pull fun w : Word => left++w)

end TapeFraming
end IsohedralPolycube
