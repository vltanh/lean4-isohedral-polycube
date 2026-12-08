module

public import IsohedralPolycube.GroundKernel
public import IsohedralPolycube.GroundTransfer

@[expose] public section
namespace IsohedralPolycube.GroundOperands
open GroundWords GroundInterpreter GroundLayout GroundTransfer GroundKernel
open StackProgram StackClock StackTransfer

def debit : Cmd Reg Glyph := .seq (pop .count) (pop .count)

def load : Cmd Reg Glyph :=
  .seq (takeWord .pos 0) (.seq (takeWord .neg 1) (.seq (takeWord .den 2)
    (.seq (takeWord .pos 3) (.seq (takeWord .neg 4) (.seq (takeWord .den 5) debit)))))

private theorem load_run (pay : Word) (a b : Fraction) (qs : List Fraction) (bs : List Bool) :
    ∃ n≤18*(a.width+b.width)+27, Exec load (store ⟨pay,a::b::qs,bs⟩) n
      (stage (store ⟨pay,qs,bs⟩) (before a b)) := by
  let s0 := store ⟨pay,a::b::qs,bs⟩
  let s1 := set2 s0 (.field .pos) (.word 0) (pack .pos (b::qs)) (bitsOf a.pos++s0 (.word 0))
  have h0 : Exec (takeWord .pos 0) s0 (6*a.pos.length+3) s1 :=
    take_run _ _ _ _ _ (by simp [s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s2 := set2 s1 (.field .neg) (.word 1) (pack .neg (b::qs)) (bitsOf a.neg++s1 (.word 1))
  have h1 : Exec (takeWord .neg 1) s1 (6*a.neg.length+3) s2 :=
    take_run _ _ _ _ _ (by simp [s1,s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s3 := set2 s2 (.field .den) (.word 2) (pack .den (b::qs)) (bitsOf a.den++s2 (.word 2))
  have h2 : Exec (takeWord .den 2) s2 (6*a.den.length+3) s3 :=
    take_run _ _ _ _ _ (by simp [s2,s1,s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s4 := set2 s3 (.field .pos) (.word 3) (pack .pos qs) (bitsOf b.pos++s3 (.word 3))
  have h3 : Exec (takeWord .pos 3) s3 (6*b.pos.length+3) s4 :=
    take_run _ _ _ _ _ (by simp [s3,s2,s1,s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s5 := set2 s4 (.field .neg) (.word 4) (pack .neg qs) (bitsOf b.neg++s4 (.word 4))
  have h4 : Exec (takeWord .neg 4) s4 (6*b.neg.length+3) s5 :=
    take_run _ _ _ _ _ (by simp [s4,s3,s2,s1,s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s6 := set2 s5 (.field .den) (.word 5) (pack .den qs) (bitsOf b.den++s5 (.word 5))
  have h5 : Exec (takeWord .den 5) s5 (6*b.den.length+3) s6 :=
    take_run _ _ _ _ _ (by simp [s5,s4,s3,s2,s1,s0,set2,StackTransfer.set,store,pack,fieldWord,List.append_assoc]) (by rfl)
  let s7 := StackTransfer.set s6 .count (s6 .count).tail
  let s8 := StackTransfer.set s7 .count (s7 .count).tail
  have d1 : Exec (pop .count) s6 1 s7 := pop_run _ _
  have d2 : Exec (pop .count) s7 1 s8 := pop_run _ _
  have tr := h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (d1.seq d2))))))
  have endState : s8=stage (store ⟨pay,qs,bs⟩) (before a b) := by
    funext r
    cases r with
    | field j => cases j <;> rfl
    | word k => fin_cases k <;> simp [s8,s7,s6,s5,s4,s3,s2,s1,s0,set2,StackTransfer.set,store,stage,before,bitsOf]
    | count => rfl
    | payload => rfl
    | bools => rfl
    | back => rfl
    | privateBank r => rfl
  rw [endState] at tr
  refine ⟨_,?_,tr⟩
  have p := field_le .pos a
  have n := field_le .neg a
  have d := field_le .den a
  have p' := field_le .pos b
  have n' := field_le .neg b
  have d' := field_le .den b
  simp only [fieldWord] at *; omega

def credit : Cmd Reg Glyph :=
  .edit fun h r => match r with
    | .count => ⟨false,[.bit (h .count).isSome]⟩
    | _ => ⟨false,[]⟩

private theorem credit_run (s : Stacks Reg Glyph) :
    Exec credit s 1 (StackTransfer.set s .count (.bit (s .count).head?.isSome::s .count)) := by
  unfold credit
  refine Exec.edit_of ?_
  funext r; cases r <;> rfl

def giveNum : Cmd Reg Glyph :=
  .seq (giveWord 6 .pos) (.seq (giveWord 7 .neg) (.seq (giveWord 8 .den) credit))

private def outWords (q : Fraction) (k : Fin 20) : Word :=
  if k=6 then q.pos else if k=7 then q.neg else if k=8 then q.den else []

private theorem give_num (pay : Word) (q : Fraction) (qs : List Fraction) (bs : List Bool) :
    ∃ n≤18*q.width+13, Exec giveNum (stage (store ⟨pay,qs,bs⟩) (outWords q)) n
      (store ⟨pay,q::qs,bs⟩) := by
  let s0 := stage (store ⟨pay,qs,bs⟩) (outWords q)
  let s1 := set2 s0 (.word 6) (.field .pos) [] (s0 (.word 6)++Glyph.sep::s0 (.field .pos))
  have h0 : Exec (giveWord 6 .pos) s0 (6*q.pos.length+3) s1 := by
    simpa [s0,s1,set2,StackTransfer.set,stage,outWords,bitsOf] using give_run 6 .pos s0 (by rfl)
  let s2 := set2 s1 (.word 7) (.field .neg) [] (s1 (.word 7)++Glyph.sep::s1 (.field .neg))
  have h1 : Exec (giveWord 7 .neg) s1 (6*q.neg.length+3) s2 := by
    simpa [s1,s0,s2,set2,StackTransfer.set,stage,outWords,bitsOf] using give_run 7 .neg s1 (by rfl)
  let s3 := set2 s2 (.word 8) (.field .den) [] (s2 (.word 8)++Glyph.sep::s2 (.field .den))
  have h2 : Exec (giveWord 8 .den) s2 (6*q.den.length+3) s3 := by
    simpa [s2,s1,s0,s3,set2,StackTransfer.set,stage,outWords,bitsOf] using give_run 8 .den s2 (by rfl)
  have c := credit_run s3
  have endState : StackTransfer.set s3 .count (.bit (s3 .count).head?.isSome::s3 .count)=store ⟨pay,q::qs,bs⟩ := by
    funext r
    cases r with
    | field j => cases j <;> simp [s3,s2,s1,s0,set2,StackTransfer.set,stage,outWords,store,pack,fieldWord,List.append_assoc]
    | word i => fin_cases i <;> simp [s3,s2,s1,s0,set2,StackTransfer.set,stage,outWords,store,bitsOf]
    | count => cases qs <;> rfl
    | payload => rfl
    | bools => rfl
    | back => rfl
    | privateBank r => rfl
  rw [endState] at c
  refine ⟨_,?_,h0.seq (h1.seq (h2.seq c))⟩
  have p := field_le .pos q; have n := field_le .neg q; have d := field_le .den q
  simp only [fieldWord] at *; omega

def giveBool : Cmd Reg Glyph := GroundTransfer.move (.word 6) .bools

def output (op : GroundKernel.Op) : Cmd Reg Glyph :=
  match op with | .plus | .times => giveNum | .test _ => giveBool

private theorem output_run (op : GroundKernel.Op) (pay : Word) (a b : Fraction) (qs : List Fraction) (bs : List Bool) :
    ∃ n≤18*(a.width+b.width+1)+13,
      Exec (output op) (stage (store ⟨pay,qs,bs⟩) (after op a b)) n
        (store (step (token op) ⟨pay,a::b::qs,bs⟩)) := by
  cases op with
  | plus =>
    have shape : after .plus a b=outWords (plus a b) := by funext k; fin_cases k <;> rfl
    rw [shape]
    obtain ⟨n,lim,h⟩ := give_num pay (plus a b) qs bs
    exact ⟨n,by have := (widths a b).1; omega,h⟩
  | times =>
    have shape : after .times a b=outWords (times a b) := by funext k; fin_cases k <;> rfl
    rw [shape]
    obtain ⟨n,lim,h⟩ := give_num pay (times a b) qs bs
    exact ⟨n,by have := (widths a b).2; omega,h⟩
  | test eq =>
    let s := stage (store ⟨pay,qs,bs⟩) (after (.test eq) a b)
    have tr := move_run (r:=Reg.word 6) (k:=Reg.bools) (by decide) (by decide) (by decide) s (by rfl)
    have endState : set2 s (.word 6) .bools [] (s (.word 6)++s .bools)=
        store (step (token (.test eq)) ⟨pay,a::b::qs,bs⟩) := by
      funext r
      cases r with
      | word i => fin_cases i <;> rfl
      | _ => rfl
    rw [endState] at tr
    exact ⟨7, by omega, by simpa [output, giveBool, s, stage, after, bitsOf] using tr⟩

def enough (h : Heads Reg Glyph) := decide (h .count=some (.bit true))

def instruction (op : GroundKernel.Op) : Cmd Reg Glyph :=
  .when enough (.seq load (.seq (kernel op) (output op))) .skip

def C := GroundKernel.K+100

/-- Load two complete fractions when available, run the fixed unsigned-word
kernel, and replace the operands by a fraction or a Boolean test result. -/
theorem run (op : GroundKernel.Op) (s : State) :
    ∃ n ≤ C*(mass s+1)^2, Exec (instruction op) (store s) n (store (step (token op) s)) := by
  have tiny (u : State) : 1 ≤ C*(mass u+1)^2 :=
    (show 1 ≤ C by unfold C; omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rcases s with ⟨pay,qs,bs⟩
  cases qs with
  | nil =>
    exact ⟨1,tiny _,
      by cases op <;> exact Exec.whenFalse rfl (Exec.skip _)⟩
  | cons a rest =>
    cases rest with
    | nil =>
      exact ⟨1,tiny _,
        by cases op <;> exact Exec.whenFalse rfl (Exec.skip _)⟩
    | cons b tail =>
      obtain ⟨l,hl,left⟩ := load_run pay a b tail bs
      obtain ⟨k,hk,mid⟩ := kernel_run op a b (store ⟨pay,tail,bs⟩)
      obtain ⟨r,hr,right⟩ := output_run op pay a b tail bs
      have program := Exec.whenTrue (q:=Cmd.skip) (g:=enough) (by rfl) (left.seq (mid.seq right))
      refine ⟨_,?_,program⟩
      let m := mass (⟨pay,a::b::tail,bs⟩ : State)+1
      have span : a.width + b.width + 1 ≤ m := by simp [m,mass] <;> omega
      have pos : 1 ≤ m := Nat.succ_pos _
      have linear : m ≤ m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ pos
      have kmax := hk.trans (Nat.mul_le_mul_left GroundKernel.K (Nat.pow_le_pow_left span 2))
      change _≤(GroundKernel.K+100)*m^2
      rw [Nat.add_mul]; omega

end IsohedralPolycube.GroundOperands
