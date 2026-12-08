module

public import IsohedralPolycube.GroundLayout

@[expose] public section
namespace IsohedralPolycube.GroundLiteral

open StackProgram StackClock StackTransfer GroundLayout GroundInterpreter GroundWords

private abbrev S := Stacks Reg Glyph
private abbrev C := Cmd Reg Glyph
private def count : Reg := .word 0
private def mark : Glyph := .bit true
private def unary := transfer Reg.payload count (· == mark) (fun _ => mark)

private def env (s : S) (raw : Word) (k : ℕ) (back : Word) : S := fun
  | .payload => bitsOf raw
  | .back => bitsOf back
  | .word i => if i=0 then List.replicate k mark else s (.word i)
  | r => s r

private def digit : C := .edit (fun h r =>
  if r=count then ⟨true,[]⟩ else if r=.payload then ⟨true,[]⟩
  else if r=.back then ⟨false,(h .payload).toList⟩ else ⟨false,[]⟩)

private def digits : C := .loop (fun h => (h count).isSome) digit

private theorem digits_exec (s : S) (k : ℕ) (w z : Word) :
    Exec digits (env s w k z) (3*k) (env s (w.drop k) 0 ((w.take k).reverse++z)) := by
  induction k generalizing w z with
  | zero => exact .loopFalse rfl
  | succ k ih =>
    have move : Exec digit (env s w (k+1) z) 1 (env s w.tail k (w.head?.toList++z)) := by
      unfold digit
      refine Exec.edit_of ?_
      funext r; cases r <;> try rfl
      case word i =>
        by_cases e : i = 0 <;> simp [change, count, env, e, Edit.apply, List.replicate_succ]
      all_goals cases w <;> rfl
    have tail := ih w.tail (w.head?.toList++z)
    have pass := Exec.loopTrue (g:=fun h => (h count).isSome) (by
      simp [heads,env,count,List.replicate_succ]) move tail
    cases w <;> simpa [digits,Nat.mul_succ,List.reverse_cons,List.append_assoc,Nat.add_comm] using pass

private def readField (j : Field) : C :=
  .seq unary (.seq (pop .payload) (.seq digits (transfer .back (.field j) (fun _ => true) id)))

private theorem split_prefix (w : Word) :
    ∃ k tail,w=List.replicate k true ++ tail ∧ (tail=[] ∨ ∃ r,tail=false::r) := by
  induction w with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b w ih =>
    cases b
    · exact ⟨0,false::w,rfl,Or.inr ⟨w,rfl⟩⟩
    · obtain ⟨k,r,e,h⟩ := ih
      exact ⟨k+1,r,by simp [List.replicate_succ,e],h⟩

private theorem cut (k : ℕ) (tail : Word) (stop : tail=[] ∨ ∃ r,tail=false::r) :
    field 0 (List.replicate k true ++ tail)=(tail.tail.take k,tail.tail.drop k) := by
  rcases stop with rfl|⟨r,rfl⟩
  · have none (m : ℕ) (a : ℕ) : field a (List.replicate m true)=([],[]) := by
      induction m generalizing a with
      | zero => rfl
      | succ m ih => simpa only [List.replicate_succ,field] using ih (a+1)
    simp [none]
  · simpa using field_header 0 k r

private theorem field_exec (j : Field) (s : S) (w : Word) (hw : s .payload=bitsOf w)
    (hc : s count=[]) (hb : s .back=[]) :
    ∃ n≤10*(w.length+1), Exec (readField j) s n
      (set2 s .payload (.field j) (bitsOf (field 0 w).2) (bitsOf (field 0 w).1++s (.field j))) := by
  obtain ⟨k,t,e,stop⟩ := split_prefix w
  have hcut : field 0 w=(t.tail.take k,t.tail.drop k) := by rw [e]; exact cut k t stop
  let a := env s t k []
  have header : Exec unary s (3*k) a := by
    have h := transfer_run (show Reg.payload≠count by decide) (· == mark) (fun _ => mark) s
      (List.replicate k mark) (bitsOf t) (by simp [hw,e,bitsOf,mark])
      (by intro x h; have := List.eq_of_mem_replicate h; simp [this])
      (by rcases stop with rfl|⟨r,rfl⟩ <;> rfl)
    unfold unary
    convert h using 1
    · simp
    · funext r; cases r <;> simp_all [a,env,count,set2,StackTransfer.set,mark,bitsOf]
      case word i => by_cases hi : i=0 <;> simp [hi,Function.update]
  let b := env s t.tail k []
  have delim : Exec (pop .payload) a 1 b := by
    convert pop_run Reg.payload a using 1
    funext r; cases r <;> try rfl
    case payload => cases t <;> rfl
  let c := env s (t.tail.drop k) 0 (t.tail.take k).reverse
  have data : Exec digits b (3*k) c := by simpa [b,c] using digits_exec s k t.tail []
  have rev := entire (show Reg.back ≠ Reg.field j from fun h => by cases h) id c
  have finish : Exec (transfer .back (.field j) (fun _ => true) id) c (3*(t.tail.take k).length)
      (set2 s .payload (.field j) (bitsOf (field 0 w).2) (bitsOf (field 0 w).1++s (.field j))) := by
    convert rev using 1
    · simp [c,env,bitsOf]
    · funext r; cases r <;> simp_all [set2, StackTransfer.set, c, env, bitsOf, List.map_reverse]
      case word i =>
        by_cases hi : i = 0
        · simp_all [hi, count]
        · simp_all [hi]
      case field k => cases j <;> cases k <;> simp [env]
  have all := header.seq (delim.seq (data.seq finish))
  refine ⟨_,?_,all⟩
  have len := congrArg List.length e
  simp at len
  have bound := List.length_take_le k t.tail
  omega

private def separators : C := .edit (fun h => fun
  | .payload => ⟨true,[]⟩
  | .count => ⟨false,[.bit (h .count).isSome]⟩
  | .field _ => ⟨false,[.sep]⟩
  | _ => ⟨false,[]⟩)

private def strip : C := .loop (fun h => (h .payload).isSome) (pop .payload)

private theorem strip_exec (s : S) (w : List Glyph) (e : s .payload=w) :
    Exec strip s (3*w.length) (StackTransfer.set s .payload []) := by
  unfold strip
  induction w generalizing s with
  | nil =>
    have same : StackTransfer.set s .payload [] = s := by rw [← e, set_self]
    rw [same]
    exact .loopFalse (by simp [heads, e])
  | cons b w ih =>
    let t := StackTransfer.set s .payload w
    have first : Exec (pop .payload) s 1 t := by simpa [t,e] using pop_run Reg.payload s
    have tail := ih t (by simp [t])
    simpa [t, Nat.mul_succ, Nat.add_comm] using
      (Exec.loopTrue (g := fun h : Heads Reg Glyph => (h Reg.payload).isSome)
        (by simp [heads, e]) first tail)

private def arm (sign : Bool) : C := .seq separators (.seq (readField (if sign then .neg else .pos))
    (.seq (readField .den) strip))

@[no_expose] def read : Cmd Reg Glyph :=
  .when (fun h => h .payload == some (.bit true)) (arm true) (arm false)

private theorem count_head (n : ℕ) : (levels n).head?.isSome=decide (0<n) := by cases n <;> rfl

private theorem arm_exec (s : State) (sign : Bool) (raw : Word)
    (z : s.payload.tail=raw) :
    ∃ n≤30*(s.payload.length+1), Exec (arm sign) (store s) n
      (store ⟨[],literal sign (field 0 raw).1 (field 0 (field 0 raw).2).1::s.nums,s.bools⟩) := by
  let j := if sign then Field.neg else .pos
  let a : S := fun
    | .count => levels (s.nums.length+1)
    | .payload => bitsOf raw
    | .field k => .sep::pack k s.nums
    | r => store s r
  have first : Exec separators (store s) 1 a := by
    unfold separators
    refine Exec.edit_of ?_
    funext r; cases r <;> try rfl
    case count => simp [a, change, heads, store, levels, count_head, Edit.apply]
    case payload => simp [a, change, store, bitsOf, Edit.apply, ← z, List.map_tail]
  let u := field 0 raw
  let v := field 0 u.2
  let b := set2 a .payload (.field j) (bitsOf u.2) (bitsOf u.1++a (.field j))
  obtain ⟨n,nb,h⟩ := field_exec j a raw rfl rfl rfl
  have h' : Exec (readField j) a n b := h
  obtain ⟨m,mb,h₂⟩ := field_exec .den b u.2 (by simp [b,set2,StackTransfer.set]) (by simp [b,a,set2,StackTransfer.set,count,store])
      (by simp [b,a,set2,StackTransfer.set,store])
  let c := set2 b .payload (.field .den) (bitsOf v.2) (bitsOf v.1++b (.field .den))
  have h₂' : Exec (readField .den) b m c := h₂
  have kill := strip_exec c (bitsOf v.2) (by simp [c,set2,StackTransfer.set])
  have done := first.seq (h'.seq (h₂'.seq kill))
  have out : StackTransfer.set c .payload []=store ⟨[],literal sign u.1 v.1::s.nums,s.bools⟩ := by
    funext r; cases r <;> try rfl
    case field f => cases f <;> cases sign <;>
      simp [j,c,b,a,set2,StackTransfer.set,store,pack,fieldWord,literal,bitsOf,List.flatMap_cons,List.append_assoc]
  have remain (w : Word) : (field 0 w).2.length ≤ w.length := by
    obtain ⟨k,t,e,h⟩ := split_prefix w
    have len := congrArg List.length e
    rw [e,cut _ _ h]
    simp; omega
  have rawBound : raw.length ≤ s.payload.length := by rw [←z,List.length_tail]; omega
  have uBound := remain raw
  have vBound := remain u.2
  refine ⟨_,?_,by simpa only [arm,out] using done⟩
  simp only [bitsOf,List.length_map] at *
  change u.2.length≤_ at uBound
  change v.2.length≤_ at vBound
  omega

theorem literal_run (s : State) : ∃ n≤80*(mass s+1),
    Exec read (store s) n (store (step .rat s)) := by
  let sign := s.payload.head?.getD false
  obtain ⟨k,lim,h⟩ := arm_exec s sign s.payload.tail rfl
  have parsed : literal sign (field 0 s.payload.tail).1 (field 0 (field 0 s.payload.tail).2).1 =
      readRat s.payload := by
    cases e : s.payload with
    | nil => simp only [sign, e, List.head?_nil, Option.getD_none, List.tail_nil, field, readRat]
    | cons b w => simp only [sign, e, List.head?_cons, Option.getD_some, List.tail_cons, readRat]
  have H : (store ⟨[],literal sign (field 0 s.payload.tail).1
      (field 0 (field 0 s.payload.tail).2).1::s.nums,s.bools⟩)=store (step .rat s) := by
    rw [parsed]
    rfl
  rw [H] at h
  have see : ((heads (store s) .payload)==some (Glyph.bit true))=sign := by
    cases e : s.payload with
    | nil => simp [heads,store,bitsOf,e,sign]
    | cons b w => cases b <;> simp [sign,e,heads,store,bitsOf]
  have budget : k+1≤80*(mass s+1) := by unfold mass; omega
  refine ⟨k+1,budget,?_⟩
  cases mode : sign with
  | false => exact Exec.whenFalse (see.trans mode) (mode ▸ h)
  | true => exact Exec.whenTrue (see.trans mode) (mode ▸ h)

end IsohedralPolycube.GroundLiteral
