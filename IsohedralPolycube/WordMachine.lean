module

public import IsohedralPolycube.StackProgram
public import IsohedralPolycube.WordColumns

@[expose] public section
namespace IsohedralPolycube.WordMachine
open StackClock StackProgram CarryTape GroundWords

inductive Reg where
  | left | right | result | rev | saved | bits | carry | verdict | enable
  deriving DecidableEq

def registers : List Reg :=
  [.left, .right, .result, .rev, .saved, .bits, .carry, .verdict, .enable]

theorem mem_registers (r : Reg) : r ∈ registers := by
  cases r <;> simp [registers]

instance : Fintype Reg := Fintype.ofList registers mem_registers

structure Memory where
  left : Word := []
  right : Word := []
  result : Word := []
  rev : Word := []
  saved : Word := []
  bits : Word := []
  carry : Word := []
  verdict : Word := []
  enable : Word := []

def Memory.store (m : Memory) : Stacks Reg Bool
  | .left => m.left | .right => m.right | .result => m.result | .rev => m.rev
  | .saved => m.saved | .bits => m.bits | .carry => m.carry | .verdict => m.verdict | .enable => m.enable

def state (x y : Word) := Memory.store {left:=x,right:=y}
def finish (w : Word) := Memory.store {result:=w}

def keep : Edit Bool := ⟨false,[]⟩
def pop : Edit Bool := ⟨true,[]⟩
def push (x : Bool) : Edit Bool := ⟨false,[x]⟩
def set (x : Bool) : Edit Bool := ⟨true,[x]⟩

def two (s : Stacks Reg Bool) (a b : Reg) (x y : Word) :=
  Function.update (Function.update s a x) b y

private theorem edit_run (f : Heads Reg Bool → Edits Reg Bool) {s t : Stacks Reg Bool}
    (h : ∀ r, (f (heads s) r).apply (s r) = t r) : Exec (.edit f) s 1 t := by
  have eq : StackProgram.change (f (heads s)) s = t := funext h
  exact eq ▸ Exec.edit f s

def move (a b : Reg) : Cmd Reg Bool :=
  .loop (fun h => (h a).isSome) (.edit (fun h k =>
    if k=a then pop else if k=b then push ((h a).getD false) else keep))

theorem move_run (a b : Reg) (ne : a≠b) (s : Stacks Reg Bool) (x y : Word) :
    Exec (move a b) (two s a b x y) (3*x.length) (two s a b [] (x.reverse++y)) := by
  induction x generalizing y with
  | nil => simpa [move] using (Exec.loopFalse (p:=Cmd.edit _) (s:=two s a b [] y)
        (g:=fun h => (h a).isSome) (by simp [heads,two,ne]))
  | cons v x ih =>
    let f : Heads Reg Bool → Edits Reg Bool := fun h k =>
      if k=a then pop else if k=b then push ((h a).getD false) else keep
    have step : Exec (.edit f) (two s a b (v::x) y) 1 (two s a b x (v::y)) := by
      apply edit_run
      intro r
      by_cases ha : r=a <;> by_cases hb : r=b <;>
        simp_all [f, heads, two, pop, push, keep, Edit.apply, Function.update]
    have tail := ih (v::y)
    change Exec (.loop (fun h => (h a).isSome) (.edit f)) _ _ _ at tail
    have out := Exec.loopTrue (g:=fun h => (h a).isSome) (by simp [heads,two,ne]) step tail
    simpa [move,f,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm] using out

def clear (a : Reg) : Cmd Reg Bool :=
  .loop (fun h => (h a).isSome) (.edit (fun _ k => if k=a then pop else keep))

theorem clear_run (a : Reg) (s : Stacks Reg Bool) (x : Word) :
    Exec (clear a) (Function.update s a x) (3*x.length) (Function.update s a []) := by
  induction x with
  | nil => exact .loopFalse (by simp [heads])
  | cons b x ih =>
    let f : Heads Reg Bool → Edits Reg Bool := fun _ k => if k=a then pop else keep
    have step : Exec (.edit f) (Function.update s a (b::x)) 1 (Function.update s a x) := by
      apply edit_run
      intro r
      by_cases e : r=a <;> simp [f, Function.update, e, pop, keep, Edit.apply]
    change Exec (.loop (fun h => (h a).isSome) (.edit f)) _ _ _ at ih
    simpa [clear,f,Nat.mul_succ,Nat.add_comm] using
      Exec.loopTrue (g:=fun h => (h a).isSome) (by simp [heads]) step ih

def digitAt (h : Heads Reg Bool) (r : Reg) := (h r).getD false

def instruction (eq : Bool) (h : Heads Reg Bool) : Edits Reg Bool :=
  let a := digitAt h .left
  let b := digitAt h .enable && digitAt h .right
  let c := digitAt h .carry
  fun
  | .left | .right => pop
  | .rev => push (parity a b c)
  | .saved => ⟨false,(h .right).toList⟩
  | .carry => set (CarryTape.carry a b c)
  | .verdict => set (nextBit eq (digitAt h .verdict) a b)
  | _ => keep

def pending (h : Heads Reg Bool) := (h .left).isSome || (h .right).isSome

def columns (eq : Bool) : Cmd Reg Bool := .loop pending (.edit (instruction eq))

private def work (m : Memory) (x y z w : Word) (c o on : Bool) :=
  {m with left:=x,right:=y,rev:=z,saved:=w,carry:=[c],verdict:=[o],enable:=[on]}

private def masked (on : Bool) (x y : Word) := (align x y).map (fun p => (p.1,on && p.2))

private theorem align_uncons {x y : Word} (ne : x≠[] ∨ y≠[]) :
    align x y=(x.head?.getD false,y.head?.getD false)::align x.tail y.tail := by
  cases x <;> cases y <;> simp_all [align]
  case cons.nil _ xs => cases xs <;> rfl

private theorem saved_step (y w : Word) :
    y.tail.reverse ++ (y.head?.toList ++ w)=y.reverse++w := by
  cases y <;> simp [List.reverse_cons,List.append_assoc]

private theorem columns_run (m : Memory) (eq on c o : Bool) (x y z w : Word) :
    Exec (columns eq) (work m x y z w c o on).store (3*(max x.length y.length))
      (work m [] [] ((lowDigits c (masked on x y)).reverse++z) (y.reverse++w)
        (lastCarry c (masked on x y)) (WordMachine.verdict eq o (masked on x y)) on).store := by
  by_cases ne : x≠[] ∨ y≠[]
  · let a := x.head?.getD false
    let b := on && y.head?.getD false
    let c' := CarryTape.carry a b c
    let o' := nextBit eq o a b
    let z' := parity a b c :: z
    let w' := y.head?.toList ++ w
    have step : Exec (.edit (instruction eq)) (work m x y z w c o on).store 1
        (work m x.tail y.tail z' w' c' o' on).store := by
      apply edit_run
      intro r
      cases r <;> rfl
    have tail := columns_run m eq on c' o' x.tail y.tail z' w'
    change Exec (.loop pending (.edit (instruction eq))) _ _ _ at tail
    have go := Exec.loopTrue (g:=pending) (by
      cases x <;> cases y <;> simp_all [pending,heads,work,Memory.store]) step tail
    have span : max x.length y.length = max x.tail.length y.tail.length + 1 := by
      cases x <;> cases y <;> simp_all [Nat.succ_max_succ]
    have list : masked on x y=(a,b)::masked on x.tail y.tail := by
      simp only [masked,align_uncons ne,List.map_cons]; rfl
    rw [list,span]
    simpa [columns,lastCarry,WordMachine.verdict,lowDigits,List.reverse_cons,List.append_assoc,
      a,b,c',o',z',w',saved_step,Nat.mul_add,Nat.add_comm] using go
  · push Not at ne
    obtain ⟨rfl,rfl⟩ := ne
    exact .loopFalse rfl
termination_by x.length+y.length
decreasing_by cases x <;> cases y <;> simp_all <;> omega

def flags (on : Bool) : Cmd Reg Bool := .edit (fun _ => fun
  | .enable => set on | .carry => set false | .verdict => set true | _ => keep)

def reset : Cmd Reg Bool := .edit (fun _ => fun
  | .enable | .carry | .verdict => pop | _ => keep)

def flush (cmp : Bool) : Cmd Reg Bool := .edit (fun h => fun
  | .rev => if cmp then keep else push (digitAt h .carry)
  | .result => if cmp then push (digitAt h .verdict) else keep
  | _ => keep)

def clean (cmp : Bool) : Cmd Reg Bool :=
  if cmp then clear .rev else move .rev .result

def binary (cmp eq : Bool) : Cmd Reg Bool :=
  .seq (flags true) (.seq (columns eq) (.seq (flush cmp) (.seq (clean cmp) (.seq (clear .saved) reset))))

private theorem move_mem (a b : Reg) (ne : a≠b) (s t : Memory)
    (eq : ∀r, t.store r=if r=b then (s.store a).reverse++s.store b else if r=a then [] else s.store r) :
    Exec (move a b) s.store (3*(s.store a).length) t.store := by
  convert move_run a b ne s.store (s.store a) (s.store b) using 1
  · funext r; by_cases e : r=a <;> by_cases f : r=b <;> simp_all [two,Function.update]
  · funext r; simp [eq,two,Function.update]

private theorem clear_mem (a : Reg) (s t : Memory)
    (eq : ∀r,t.store r=if r=a then [] else s.store r) :
    Exec (clear a) s.store (3*(s.store a).length) t.store := by
  convert clear_run a s.store (s.store a) using 1
  · funext r; by_cases e : r=a <;> simp_all [Function.update]
  · funext r; simp [eq,Function.update]

theorem binary_run (cmp eq : Bool) (x y : Word) :
    ∃ k≤100*(x.length+y.length+1)^2, Exec (binary cmp eq) (state x y) k
      (finish (if cmp then [orderBit eq (GroundWords.compare x y)] else add x y)) := by
  let base : Memory := {}
  let cs := align x y
  let d := (lowDigits false cs).reverse
  let c := lastCarry false cs
  let o := verdict eq true cs
  let a := work base x y [] [] false true true
  let b := work base [] [] d y.reverse c o true
  have f : Exec (flags true) (state x y) 1 a.store := by
    unfold flags
    apply edit_run
    intro r
    cases r <;> rfl
  have pass : Exec (columns eq) a.store (3*max x.length y.length) b.store := by
    simpa [a,b,masked,align_mask,cs,c,o,d] using columns_run base eq true false true x y [] []
  let t := {b with rev:=if cmp then d else c::d,result:=if cmp then [o] else []}
  have send : Exec (flush cmp) b.store 1 t.store := by
    unfold flush
    apply edit_run
    intro r
    cases r <;> cases cmp <;> rfl
  let w := if cmp then [o] else (c::d).reverse
  let u := {t with rev:=[],result:=w}
  have wipe : Exec (clean cmp) t.store (3*t.rev.length) u.store := by
    cases cmp
    · apply move_mem _ _ (by decide)
      intro r; cases r <;> simp [Memory.store,t,u,w]
    · apply clear_mem
      intro r; cases r <;> rfl
  let v := {u with saved:=[]}
  have saved : Exec (clear .saved) u.store (3*y.length) v.store := by
    simpa [u,t,b,work,Memory.store] using clear_mem .saved u v (by intro r; cases r <;> rfl)
  have last : Exec reset v.store 1 (finish w) := by
    unfold reset
    apply edit_run
    intro r
    cases r <;> rfl
  have done := f.seq (pass.seq (send.seq (wipe.seq (saved.seq last))))
  have same : w=(if cmp then [orderBit eq (GroundWords.compare x y)] else add x y) := by
    cases cmp <;> simp [w,o,c,d,cs,add_columns,verdict_computes]
  refine ⟨_, ?_, by rw [← same]; exact done⟩
  have len : t.rev.length ≤ max x.length y.length+1 := by
    cases cmp <;> simp [t,d,cs,low_len,align_len]
  nlinarith [le_max_left x.length y.length,le_max_right x.length y.length,
    Nat.le_add_right x.length y.length, show max x.length y.length≤x.length+y.length by omega,
    Nat.zero_le ((x.length+y.length)^2)]

private def station (acc y bits : Word) : Memory := {left:=acc,right:=y,bits:=bits}

def round : Cmd Reg Bool :=
  .seq (columns false) (.seq (move .rev .left) (.seq (move .saved .right) reset))

private def low (on : Bool) (x y : Word) := lowDigits false (masked on x y)

private theorem low_length (on : Bool) (x y : Word) : (low on x y).length=max x.length y.length := by
  simp [low,masked,low_len,align_len]

private theorem round_run (on : Bool) (x y bs : Word) :
    Exec round (work (station [] [] bs) x y [] [] false true on).store
      (6*max x.length y.length+3*y.length+4) (station (low on x y) y bs).store := by
  let base := station [] [] bs
  let cs := masked on x y
  let b := work base [] [] (low on x y).reverse y.reverse (lastCarry false cs)
    (verdict false true cs) on
  have h := columns_run base false on false true x y [] []
  have h₁ : Exec (columns false) (work base x y [] [] false true on).store (3*max x.length y.length) b.store := by
    simpa [b,cs,low] using h
  let c := {b with rev:=[],left:=low on x y}
  have h₂ : Exec (move .rev .left) b.store (3*max x.length y.length) c.store := by
    have out := move_mem .rev .left (by decide) b c (by
      intro r; cases r <;> simp [Memory.store,b,c,work])
    simpa [b,work,Memory.store,low_length] using out
  let d := {c with right:=y,saved:=[]}
  have h₃ : Exec (move .saved .right) c.store (3*y.length) d.store := by
    have out := move_mem .saved .right (by decide) c d (by
      intro r; cases r <;> simp [Memory.store,b,c,d,work])
    simpa [c,b,work,Memory.store] using out
  have h₄ : Exec reset d.store 1 (station (low on x y) y bs).store := by
    unfold reset
    apply edit_run
    intro r
    cases r <;> rfl
  convert h₁.seq (h₂.seq (h₃.seq h₄)) using 1 <;> first | rfl | omega

private theorem low_zero (y : Word) : low false [] y=zero y.length := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    cases b <;> exact congrArg (false :: ·) ih

def takeBit : Cmd Reg Bool := .edit (fun h => fun
  | .left => push false
  | .bits => pop
  | .enable => set (digitAt h .bits)
  | .carry => set false
  | .verdict => set true
  | _ => keep)

def remaining (h : Heads Reg Bool) := (h .bits).isSome

def digitLoop : Cmd Reg Bool := .loop remaining (.seq takeBit round)

private theorem digit_run (y : Word) (N : ℕ) (acc bs : Word)
    (width : y.length≤acc.length) (room : acc.length+bs.length≤N) :
    ∃ n≤bs.length*(9*N+8), Exec digitLoop (station acc y bs).store n
      (station (bs.foldl (fun v b => productStep b v y) acc) y []).store := by
  induction bs generalizing acc with
  | nil => exact ⟨0,by simp,.loopFalse rfl⟩
  | cons b bs ih =>
    let acc' := productStep b acc y
    have len : acc'.length=acc.length+1 := by
      change (low b (false::acc) y).length=_
      rw [low_length,max_eq_left (by simp; omega)] <;> rfl
    have room' : acc'.length+bs.length≤N := by
      simp only [len, List.length_cons] at room ⊢
      omega
    obtain ⟨n,hn,tail⟩ := ih acc' (by omega) room'
    have setup : Exec takeBit (station acc y (b::bs)).store 1
        (work (station [] [] bs) (false::acc) y [] [] false true b).store := by
      unfold takeBit
      apply edit_run
      intro r
      cases r <;> rfl
    have row := setup.seq (round_run b (false::acc) y bs)
    have go := Exec.loopTrue (g:=remaining) (by rfl) row tail
    refine ⟨_,?_,go⟩
    simp only [List.length_cons] at room ⊢
    rw [Nat.add_mul, one_mul]
    omega

def product : Cmd Reg Bool :=
  .seq (move .left .bits) (.seq (flags false) (.seq round (.seq digitLoop
    (.seq (clear .right) (.seq (move .left .rev) (move .rev .result))))))

theorem product_run_native (x y : Word) :
    ∃ n≤100*(x.length+y.length+1)^2, Exec product (state x y) n (finish (mul x y)) := by
  let N := x.length+y.length
  let src : Memory := {left:=x,right:=y}
  let a := station [] y x.reverse
  have h₁ : Exec (move .left .bits) (state x y) (3*x.length) a.store := by
    exact move_mem .left .bits (by decide) src a (by intro r; cases r <;> simp [src,a,station,Memory.store])
  have h₂ : Exec (flags false) a.store 1 (work (station [] [] x.reverse) [] y [] [] false true false).store := by
    unfold flags
    apply edit_run
    intro r
    cases r <;> rfl
  have h₃ : Exec round (work (station [] [] x.reverse) [] y [] [] false true false).store
      (6*y.length+3*y.length+4) (station (zero y.length) y x.reverse).store := by
    simpa only [List.length_nil,Nat.zero_max,low_zero] using round_run false [] y x.reverse
  obtain ⟨k,hk,loop⟩ := digit_run y N (zero y.length) x.reverse (by simp [zero])
    (by simp [N,zero,Nat.add_comm])
  rw [product_run] at loop
  let c := station (mul x y) y []
  let d := station (mul x y) [] []
  have h₅ : Exec (clear .right) c.store (3*y.length) d.store :=
    clear_mem .right c d (by intro r; cases r <;> rfl)
  let e : Memory := {rev:=(mul x y).reverse}
  have h₆ : Exec (move .left .rev) d.store (3*N) e.store := by
    have h := move_mem .left .rev (by decide) d e (by intro r; cases r <;> simp [d,e,station,Memory.store])
    simpa [d,station,Memory.store,mul_len,N] using h
  have h₇ : Exec (move .rev .result) e.store (3*N) (finish (mul x y)) := by
    let f : Memory := {result:=mul x y}
    have h := move_mem .rev .result (by decide) e f (by intro r; cases r <;> simp [e,f,Memory.store])
    simpa [e,f,finish,Memory.store,mul_len,N] using h
  have go := h₁.seq (h₂.seq (h₃.seq (loop.seq (h₅.seq (h₆.seq h₇)))))
  refine ⟨_,?_,go⟩
  simp only [List.length_reverse] at hk
  have z : x.length*(9*N+8)≤N*(9*N+8) := Nat.mul_le_mul_right _ (by dsimp [N]; omega)
  dsimp [N] at *
  nlinarith [Nat.zero_le (x.length*y.length)]

end IsohedralPolycube.WordMachine
