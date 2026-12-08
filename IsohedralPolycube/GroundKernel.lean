module
public import IsohedralPolycube.GroundRegisters
@[expose] public section
namespace IsohedralPolycube.GroundKernel
open GroundLayout GroundWords StackProgram StackClock StackTransfer

inductive Arithmetic where | add | mul | compare (eq : Bool)
  deriving Fintype
def arithmetic : Arithmetic → Word → Word → Word
  | .add => GroundWords.add | .mul => GroundWords.mul
  | .compare e => fun x y => [WordMachine.orderBit e (GroundWords.compare x y)]

def primitive : Arithmetic → Cmd WordMachine.Reg Bool
  | .add => WordMachine.binary false false | .mul => WordMachine.product | .compare e => WordMachine.binary true e

theorem primitive_run (op : Arithmetic) (x y : Word) :
    ∃ n≤100*(x.length+y.length+1)^2, Exec (primitive op) (WordMachine.state x y) n
      (WordMachine.finish (arithmetic op x y)) := by
  cases op with
  | add => exact WordMachine.binary_run false false x y
  | mul => exact WordMachine.product_run_native x y
  | compare e => exact WordMachine.binary_run true e x y

theorem arithmetic_len (op : Arithmetic) (x y : Word) :
    (arithmetic op x y).length ≤ x.length+y.length+1 := by
  cases op <;> simp [arithmetic,add_len,mul_len] <;> omega

/-- Copy both operands before writing the destination. An assignment can
therefore store its result in one of the input registers. -/
def assign (op : Arithmetic) (dst l r : Fin 20) : Cmd Reg Glyph :=
  .seq (copy (.word l) (.privateBank .left) .back id)
    (.seq (copy (.word r) (.privateBank .right) .back id)
      (.seq (scope.lift (primitive op)) (.seq (GroundTransfer.clear (.word dst))
        (GroundTransfer.move (.privateBank .result) (.word dst)))))

theorem assign_run (op : Arithmetic) (d l r : Fin 20) (w : Words) (base : Stacks Reg Glyph)
    (B : ℕ) (bounded : ∀i,(w i).length ≤ B) :
    ∃ n≤1000*(B+1)^2, Exec (assign op d l r) (stage base w) n
      (stage base (Function.update w d (arithmetic op (w l) (w r)))) := by
  let s := stage base w
  let a := StackTransfer.set s (.privateBank .left) (bitsOf (w l))
  let b := scope.install (WordMachine.state (w l) (w r)) s
  let res := arithmetic op (w l) (w r)
  let c := scope.install (WordMachine.finish res) s
  let e := StackTransfer.set c (.word d) []
  have one : Exec (copy (.word l) (.privateBank .left) .back id) s (6*(w l).length+1) a := by
    simpa [s,a,stage,bitsOf] using copy_run (r:=.word l) (k:=.privateBank .left) (back:=.back)
      (by simp) (by simp) (by simp) id s rfl
  have b_eq : StackTransfer.set a (.privateBank .right) (bitsOf (w r))=b := by
    funext k
    cases k <;> simp [a,b,s,stage,StackTransfer.set,scope,Scope.install,WordMachine.state,WordMachine.Memory.store,bitsOf]
    rename_i reg
    cases reg <;> rfl
  have two : Exec (copy (.word r) (.privateBank .right) .back id) a (6*(w r).length+1) b := by
    rw [← b_eq]
    simpa [a,s,StackTransfer.set,stage,bitsOf] using copy_run (r:=.word r) (k:=.privateBank .right) (back:=.back)
      (by simp) (by simp) (by simp) id a (by simp [a,StackTransfer.set,s,stage])
  obtain ⟨k,hk,z⟩ := primitive_run op (w l) (w r)
  have three : Exec (scope.lift (primitive op)) b k c := scope.run z s
  have cw : c (.word d)=bitsOf (w d) := rfl
  have four : Exec (GroundTransfer.clear (.word d)) c (3*(w d).length) e := by
    simpa only [e,cw,bitsOf,List.length_map] using GroundTransfer.clear_run (.word d) c
  have final : set2 e (.privateBank .result) (.word d) [] (e (.privateBank .result)++e (.word d)) =
      stage base (Function.update w d res) := by
    funext k
    cases k with
    | privateBank reg => cases reg <;> simp [e,c,s,scope,Scope.install,WordMachine.finish,
        WordMachine.Memory.store,set2,StackTransfer.set,stage,bitsOf]
    | word j => by_cases dj : j=d <;> simp_all [e,c,s,scope,Scope.install,WordMachine.finish,
        WordMachine.Memory.store,set2,StackTransfer.set,stage,bitsOf,Function.update]
    | _ => rfl
  have five := GroundTransfer.move_run (r:=.privateBank .result) (k:=.word d) (by simp)
    (by simp) (by simp) e (by simp [e,c,s,StackTransfer.set,scope,Scope.install,stage])
  rw [final] at five
  have len : (e (.privateBank .result)).length=res.length := by simp [e,c,s,scope,Scope.install,
    WordMachine.finish,WordMachine.Memory.store,StackTransfer.set,stage,bitsOf]
  rw [len] at five
  have run := Exec.seq one (Exec.seq two (Exec.seq three (Exec.seq four five)))
  refine ⟨_,?_,run⟩
  have hx := bounded l; have hy := bounded r; have hd := bounded d
  have hres := arithmetic_len op (w l) (w r)
  have hsq := Nat.pow_le_pow_left (show (w l).length+(w r).length+1≤2*(B+1) by omega) 2
  dsimp [res] at *
  nlinarith

inductive Line where
  | assign (op : Arithmetic) (d l r : Fin 20)
  | clear (d : Fin 20)

def command : Line → Cmd Reg Glyph
  | .assign op d l r => assign op d l r | .clear d => GroundTransfer.clear (.word d)
def effect : Line → Words → Words
  | .assign op d l r,w => Function.update w d (arithmetic op (w l) (w r))
  | .clear d,w => Function.update w d []

theorem line_run (a : Line) (w : Words) (base : Stacks Reg Glyph) (B : ℕ)
    (h : ∀i,(w i).length ≤ B) :
    ∃ n≤1000*(B+1)^2, Exec (command a) (stage base w) n (stage base (effect a w)) := by
  cases a with
  | assign op d l r => exact assign_run op d l r w base B h
  | clear d =>
    have z := GroundTransfer.clear_run (.word d) (stage base w)
    have e : StackTransfer.set (stage base w) (.word d) []=stage base (Function.update w d []) := by
      funext k; cases k <;> simp [StackTransfer.set,stage,Function.update,bitsOf] <;> split <;> simp_all
    rw [e] at z
    exact ⟨3*(w d).length, by have := h d; nlinarith,
      by simpa [command, effect, stage, bitsOf] using z⟩

theorem effect_bound (a : Line) (w : Words) (B : ℕ) (h : ∀i,(w i).length ≤ B) :
    ∀i,(effect a w i).length≤2*B+1 := by
  intro i
  cases a with
  | clear d => by_cases e : i=d <;> simp [effect,Function.update,e] <;> have := h i <;> omega
  | assign op d l r =>
    by_cases e : i=d <;> simp [effect,Function.update,e] <;>
      have := h l <;> have := h r <;> have := h i <;> have := arithmetic_len op (w l) (w r) <;> omega

def commands (xs : List Line) := xs.foldr (fun a q => (command a).seq q) .skip
def execute (xs : List Line) (w : Words) := xs.foldl (fun v a => effect a v) w
def budget : List Line → ℕ | [] => 0 | _::r => 1001+4*budget r

theorem schedule_run (xs : List Line) (w : Words) (base : Stacks Reg Glyph) (B : ℕ)
    (h : ∀i,(w i).length ≤ B) : ∃ n ≤ budget xs*(B+1)^2,
      Exec (commands xs) (stage base w) n (stage base (execute xs w)) := by
  induction xs generalizing w B with
  | nil => exact ⟨0,by simp [budget],.skip _⟩
  | cons a xs ih =>
    obtain ⟨t,ht,z⟩ := line_run a w base B h
    obtain ⟨j,hj,next⟩ := ih (effect a w) (2*B+1) (effect_bound a w B h)
    refine ⟨t+1+j,?_,.seq z next⟩
    have eq : (2*B+1+1)^2=4*(B+1)^2 := by ring
    rw [eq] at hj
    have pos : 1 ≤ (B+1)^2 := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ (1000*(B+1)^2 + (B+1)^2) + budget xs*(4*(B+1)^2) :=
        Nat.add_le_add (Nat.add_le_add ht pos) hj
      _ = _ := by simp only [budget]; ring

def pair (out a b c d : Fin 20) : List Line :=
  [.assign .mul 9 a b,.assign .mul 10 c d,.assign .add out 9 10]

def schedule (op : Op) : List Line :=
  let finish := ([0,1,2,3,4,5,9,10] : List (Fin 20)).map Line.clear
  match op with
  | .plus => pair 6 0 5 3 2 ++ pair 7 1 5 4 2 ++ [.assign .mul 8 2 5] ++ finish
  | .times => pair 6 0 3 1 4 ++ pair 7 0 4 1 3 ++ [.assign .mul 8 2 5] ++ finish
  | .test eq => pair 6 0 5 4 2 ++ pair 7 3 2 1 5 ++ [.assign (.compare eq) 6 6 7,.clear 7] ++ finish

theorem schedule_result (op : Op) (a b : Fraction) : execute (schedule op) (before a b)=after op a b := by
  funext j
  cases op with
  | plus | times => fin_cases j <;> rfl
  | test eq => cases eq <;> fin_cases j <;> rfl

def kernel (op : Op) := commands (schedule op)
def K := Finset.univ.sup (fun op : Op => budget (schedule op))

theorem kernel_run (op : Op) (a b : Fraction) (base : Stacks Reg Glyph) :
    ∃ n ≤ K*(a.width+b.width+1)^2, Exec (kernel op) (stage base (before a b)) n (stage base (after op a b)) := by
  have bound (i : Fin 20) : (before a b i).length ≤ a.width+b.width := by
    fin_cases i <;> simp [before,Fraction.width] <;> omega
  obtain ⟨n,h,z⟩ := schedule_run (schedule op) (before a b) base _ bound
  exact ⟨n,h.trans (Nat.mul_le_mul_right _ (Finset.le_sup (f:=fun x : Op => budget (schedule x))
    (Finset.mem_univ op))),by simpa only [kernel,schedule_result] using z⟩

end IsohedralPolycube.GroundKernel
