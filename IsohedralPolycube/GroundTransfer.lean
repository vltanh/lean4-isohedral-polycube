module
public import IsohedralPolycube.GroundLayout
@[expose] public section
namespace IsohedralPolycube.GroundTransfer
open GroundLayout StackProgram StackClock StackTransfer

def clear (r : Reg) : Cmd Reg Glyph := .loop (fun h => (h r).isSome) (pop r)

theorem clear_run (r : Reg) (s : Stacks Reg Glyph) : Exec (clear r) s (3*(s r).length) (StackTransfer.set s r []) := by
  have aux (w : List Glyph) (s : Stacks Reg Glyph) (h : s r=w) :
      Exec (clear r) s (3*w.length) (StackTransfer.set s r []) := by
    induction w generalizing s with
    | nil =>
      have same : StackTransfer.set s r [] = s := by
        simpa only [h] using set_self s r
      rw [same]
      exact Exec.loopFalse (by simp [heads, h])
    | cons a w ih =>
      have first : Exec (pop r) s 1 (StackTransfer.set s r w) := by simpa [h] using pop_run r s
      have z := Exec.loopTrue (g:=fun h : Heads Reg Glyph => (h r).isSome) (by simp [heads,h]) first
        (ih (StackTransfer.set s r w) (by simp))
      simpa [clear,Nat.mul_succ,Nat.add_comm] using z
  exact aux _ _ rfl

def move (r k : Reg) : Cmd Reg Glyph := .seq (transfer r .back (fun _ => true) id)
  (transfer .back k (fun _ => true) id)

theorem move_run {r k : Reg} (rk : r≠k) (rb : r≠.back) (kb : k≠.back)
    (s : Stacks Reg Glyph) (h : s .back=[]) :
    Exec (move r k) s (6*(s r).length+1) (set2 s r k [] (s r++s k)) := by
  let t := set2 s r .back [] (s r).reverse
  have a : Exec (transfer r .back (fun _=>true) id) s (3*(s r).length) t := by
    simpa [t,h] using entire rb id s
  have z := Exec.seq a (entire (Ne.symm kb) id t)
  unfold move
  convert z using 1
  · simp [t,set2,StackTransfer.set]; omega
  · funext i
    by_cases i1 : i=r <;> by_cases i2 : i=k <;> by_cases i3 : i=.back <;>
      simp_all [t,set2,StackTransfer.set]

def takeWord (j : Field) (k : Fin 20) : Cmd Reg Glyph :=
  .seq (transfer (.field j) .back isBit id) (.seq (pop (.field j))
    (transfer .back (.word k) (fun _ => true) id))

theorem take_run (j : Field) (k : Fin 20) (s : Stacks Reg Glyph) (x : Word) (tail : List Glyph)
    (hr : s (.field j)=bitsOf x++Glyph.sep::tail) (h : s .back=[]) :
    Exec (takeWord j k) s (6*x.length+3)
      (set2 s (.field j) (.word k) tail (bitsOf x++s (.word k))) := by
  let t := set2 s (.field j) .back (.sep::tail) (bitsOf x).reverse
  have onlyBits : ∀ a ∈ bitsOf x, isBit a = true := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rfl
  have one : Exec (transfer (.field j) .back isBit id) s (3*x.length) t := by
    simpa [t,h,bitsOf] using transfer_run (r:=.field j) (k:=.back) (by simp) isBit id s
      (bitsOf x) (.sep::tail) hr onlyBits rfl
  let u := StackTransfer.set t (.field j) tail
  have two : Exec (pop (.field j)) t 1 u := by simpa [t,u,set2,StackTransfer.set] using pop_run (.field j) t
  have three := entire (r:=Reg.back) (k:=.word k) (by simp) id u
  have run := Exec.seq one (Exec.seq two three)
  unfold takeWord
  convert run using 1
  · simp [u,t,set2,StackTransfer.set,bitsOf]; omega
  · funext i
    cases i <;> simp_all [u, t, set2, StackTransfer.set, Function.update]

def giveWord (k : Fin 20) (j : Field) : Cmd Reg Glyph :=
  .seq (push (.field j) [.sep]) (move (.word k) (.field j))

theorem give_run (k : Fin 20) (j : Field) (s : Stacks Reg Glyph) (h : s .back=[]) :
    Exec (giveWord k j) s (6*(s (.word k)).length+3)
      (set2 s (.word k) (.field j) [] (s (.word k)++Glyph.sep::s (.field j))) := by
  let t := StackTransfer.set s (.field j) (Glyph.sep::s (.field j))
  have a : Exec (push (.field j) [.sep]) s 1 t := push_run _ _ _
  have b := move_run (r:=.word k) (k:=.field j) (by simp) (by simp) (by simp) t
    (by simp [t, StackTransfer.set, h])
  have run := Exec.seq a b
  unfold giveWord
  convert run using 1
  · simp [t,StackTransfer.set]; omega
  · funext i
    cases i <;> simp_all [t, set2, StackTransfer.set, Function.update]

end IsohedralPolycube.GroundTransfer
