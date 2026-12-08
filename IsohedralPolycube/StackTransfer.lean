module
public import IsohedralPolycube.StackScope
@[expose] public section
namespace IsohedralPolycube.StackTransfer
open StackProgram StackClock

variable {R A : Type} [DecidableEq R]
def set (s : Stacks R A) (r : R) (w : List A) := Function.update s r w
@[simp] theorem set_self (s : Stacks R A) (r : R) : set s r (s r)=s := by simp [set]
@[simp] theorem set_get (s : Stacks R A) (r : R) (w : List A) : set s r w r=w := by simp [set]
theorem set_other (s : Stacks R A) {r k : R} (h : k≠r) (w : List A) : set s r w k=s k := by simp [set,h]
@[simp] theorem set_twice (s : Stacks R A) (r : R) (x y : List A) :
    set (set s r x) r y=set s r y := by simp [set]

def set2 (s : Stacks R A) (r k : R) (a b : List A) := set (set s r a) k b

def pop (r : R) : Cmd R A := .edit fun _ k => if r=k then ⟨true,[]⟩ else ⟨false,[]⟩
def push (r : R) (w : List A) : Cmd R A := .edit fun _ k =>
  if r=k then ⟨false,w⟩ else ⟨false,[]⟩

theorem pop_run (r : R) (s : Stacks R A) : Exec (pop r) s 1 (set s r (s r).tail) := by
  unfold pop
  refine Exec.edit_of ?_
  funext k
  by_cases h : r=k <;> simp_all [pop,change,set,Edit.apply,Ne.symm]

theorem push_run (r : R) (w : List A) (s : Stacks R A) : Exec (push r w) s 1 (set s r (w++s r)) := by
  unfold push
  refine Exec.edit_of ?_
  funext k
  by_cases h : r=k <;> simp_all [push,change,set,Edit.apply,Ne.symm]

def shiftOne (r k : R) (f : A → A) : Cmd R A := .edit fun h i =>
  if i=r then ⟨true,[]⟩ else if i=k then ⟨false,(h r).toList.map f⟩ else ⟨false,[]⟩

theorem shift_run {r k : R} (neq : r≠k) (f : A → A) (s : Stacks R A)
    {a : A} {xs : List A} (h : s r=a::xs) :
    Exec (shiftOne r k f) s 1 (set2 s r k xs (f a::s k)) := by
  unfold shiftOne
  refine Exec.edit_of ?_
  funext i
  by_cases ri : i=r <;> by_cases ki : i=k <;> simp_all [shiftOne,change,set2,set,heads,Edit.apply]

def transfer (r k : R) (p : A → Bool) (f : A → A) : Cmd R A :=
  .loop (fun h => (h r).any p) (shiftOne r k f)

theorem compose2 {r k : R} (neq : r≠k) (s : Stacks R A) (a b c d : List A) :
    set2 (set2 s r k a b) r k c d=set2 s r k c d := by
  funext i
  by_cases A : i=r <;> by_cases B : i=k <;> simp_all [set2,set]

theorem transfer_run {r k : R} (neq : r≠k) (p : A → Bool) (f : A → A)
    (s : Stacks R A) (xs rest : List A) (hr : s r=xs++rest)
    (take : ∀a∈xs,p a=true) (stop : rest.head?.any p=false) :
    Exec (transfer r k p f) s (3*xs.length)
      (set2 s r k rest ((xs.map f).reverse++s k)) := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append] at hr
    have z : set2 s r k rest (s k)=s := by rw [set2, ← hr, set_self, set_self]
    simpa [transfer, z] using (Exec.loopFalse (p:=shiftOne r k f) (s:=s) (g:=fun h => (h r).any p)
      (by simpa [heads,hr] using stop))
  | cons a xs ih =>
    let next := set2 s r k (xs++rest) (f a::s k)
    have h := shift_run neq f s (a:=a) (xs:=xs++rest) (by simpa using hr)
    have r' : next r=xs++rest := by simp [next,set2,set,neq]
    have k' : next k=f a::s k := by simp [next,set2,set]
    have later := ih next r' (fun b hb => take b (by simp [hb]))
    have run := Exec.loopTrue (g:=fun h : Heads R A => (h r).any p)
      (by simp [heads,hr,take a (by simp)]) h later
    simpa [transfer,next,k',compose2 neq,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm,
      Nat.add_left_comm,Nat.add_assoc] using run

theorem entire {r k : R} (neq : r≠k) (f : A → A) (s : Stacks R A) :
    Exec (transfer r k (fun _ => true) f) s (3*(s r).length)
      (set2 s r k [] (((s r).map f).reverse++s k)) :=
  transfer_run neq _ f s (s r) [] (by simp) (by simp) rfl

/-- Copy a complete register while retaining its source and prefixing an
existing destination. This needs an empty scratch register. -/
def restore (r k back : R) (f : A → A) : Cmd R A := .edit fun h i =>
  if i=back then ⟨true,[]⟩ else if i=r then ⟨false,(h back).toList⟩
    else if i=k then ⟨false,(h back).toList.map f⟩ else ⟨false,[]⟩

def copy (r k back : R) (f : A → A) : Cmd R A :=
  .seq (transfer r back (fun _ => true) id)
    (.loop (fun h => (h back).isSome) (restore r k back f))

private theorem refill {r k back : R} (rk : r≠k) (rb : r≠back) (kb : k≠back)
    (f : A → A) (xs : List A) (s : Stacks R A) (h : s back=xs) :
    Exec (.loop (fun h => (h back).isSome) (restore r k back f)) s (3*xs.length)
      (set (set2 s r k (xs.reverse++s r) ((xs.map f).reverse++s k)) back []) := by
  induction xs generalizing s with
  | nil =>
    have same : set (set2 s r k (s r) (s k)) back []=s := by simp [set2,← h]
    simpa [same] using (Exec.loopFalse (g:=fun h : Heads R A => (h back).isSome)
      (p:=restore r k back f) (s:=s) (by simp [heads,h]))
  | cons a xs ih =>
    let t := set (set2 s r k (a::s r) (f a::s k)) back xs
    have step : Exec (restore r k back f) s 1 t := by
      unfold restore
      refine Exec.edit_of ?_
      funext i
      by_cases i1 : i=r <;> by_cases i2 : i=k <;> by_cases i3 : i=back <;>
        simp_all [restore,t,change,set2,set,heads,Edit.apply]
    have goal := Exec.loopTrue (g:=fun h : Heads R A => (h back).isSome)
      (by simp [heads,h]) step (ih t (by simp [t,set]))
    convert goal using 1
    · simp [Nat.mul_succ]; omega
    · funext i
      by_cases i1 : i=r <;> by_cases i2 : i=k <;> by_cases i3 : i=back <;>
        simp_all [t,set2,set,List.reverse_cons,List.append_assoc]

theorem copy_run {r k back : R} (rk : r≠k) (rb : r≠back) (kb : k≠back)
    (f : A → A) (s : Stacks R A) (empty : s back=[]) : Exec (copy r k back f) s (6*(s r).length+1)
      (set s k ((s r).map f++s k)) := by
  let t := set2 s r back [] (s r).reverse
  have first : Exec (transfer r back (fun _=>true) id) s (3*(s r).length) t := by
    simpa [t,empty] using entire rb id s
  have pair := Exec.seq first (refill rk rb kb f (s r).reverse t (by simp [t,set2,set]))
  unfold copy
  convert pair using 1
  · rw [List.length_reverse]; omega
  · funext i
    by_cases i1 : i=r <;> by_cases i2 : i=k <;> by_cases i3 : i=back <;>
      simp_all [t,set2,set,List.map_reverse,List.append_assoc]

end IsohedralPolycube.StackTransfer
