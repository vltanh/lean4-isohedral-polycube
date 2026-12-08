module
public import IsohedralPolycube.StackTrace
@[expose] public section
namespace IsohedralPolycube.StackProgram
open StackClock

abbrev Stacks (R A : Type) := R → List A
abbrev Edits (R A : Type) := R → Edit A
def heads (s : Stacks R A) : Heads R A := fun r => (s r).head?
def change (e : Edits R A) (s : Stacks R A) : Stacks R A := fun r => (e r).apply (s r)
def idle : Edits R A := fun _ => ⟨false,[]⟩
@[simp] theorem idle_change (s : Stacks R A) : change idle s=s := rfl

inductive Cmd (R A : Type) : Type 1 where
  | skip | edit (e : Heads R A → Edits R A) | seq (p q : Cmd R A)
  | when (test : Heads R A → Bool) (p q : Cmd R A)
  | loop (test : Heads R A → Bool) (p : Cmd R A)

inductive Exec : Cmd R A → Stacks R A → ℕ → Stacks R A → Prop where
  | skip (s) : Exec .skip s 0 s
  | edit (e s) : Exec (.edit e) s 1 (change (e (heads s)) s)
  | seq {p q s t u n m} : Exec p s n t → Exec q t m u → Exec (.seq p q) s (n+1+m) u
  | whenTrue {g p q s n u} : g (heads s)=true → Exec p s n u → Exec (.when g p q) s (n+1) u
  | whenFalse {g p q s n u} : g (heads s)=false → Exec q s n u → Exec (.when g p q) s (n+1) u
  | loopFalse {g p s} : g (heads s)=false → Exec (.loop g p) s 0 s
  | loopTrue {g p s t u n m} : g (heads s)=true → Exec p s n t → Exec (.loop g p) t m u →
      Exec (.loop g p) s (n+2+m) u

theorem Exec.edit_of {e : Heads R A → Edits R A} {s t : Stacks R A}
    (result : change (e (heads s)) s = t) : Exec (.edit e) s 1 t :=
  result ▸ Exec.edit e s

def PC : Cmd R A → Type
  | .skip => Unit | .edit _ => Bool | .seq p q => Sum (PC p) (PC q)
  | .when _ p q => Option (Sum (PC p) (PC q)) | .loop _ p => Option (PC p)

noncomputable instance finite (p : Cmd R A) : Fintype (PC p) := by
  induction p with
  | skip => exact inferInstanceAs (Fintype Unit)
  | edit => exact inferInstanceAs (Fintype Bool)
  | seq _ _ hp hq => exact inferInstanceAs (Fintype (Sum _ _))
  | when _ _ _ hp hq => exact inferInstanceAs (Fintype (Option (Sum _ _)))
  | loop _ _ hp => exact inferInstanceAs (Fintype (Option _))

def entry : (p : Cmd R A) → PC p
  | .skip => () | .edit _ => false | .seq p _ => .inl (entry p)
  | .when _ _ _ => none | .loop _ _ => none

abbrev Rule (R A S : Type) := S → Heads R A → Option (S×Edits R A)
def redirect (f : S → T) (done : Option (T×Edits R A)) : Option (S×Edits R A) → Option (T×Edits R A)
  | none => done | some (s,e) => some (f s,e)

def rule : (p : Cmd R A) → Rule R A (PC p)
  | .skip,_,_ => none
  | .edit e,false,h => some (true,e h)
  | .edit _,true,_ => none
  | .seq p q,.inl s,h => redirect Sum.inl (some (.inr (entry q),idle)) (rule p s h)
  | .seq _ q,.inr s,h => redirect Sum.inr none (rule q s h)
  | .when g p q,none,h => some (if g h then some (.inl (entry p)) else some (.inr (entry q)),idle)
  | .when _ p _,some (.inl s),h => redirect (some ∘ Sum.inl) none (rule p s h)
  | .when _ _ q,some (.inr s),h => redirect (some ∘ Sum.inr) none (rule q s h)
  | .loop g p,none,h => if g h then some (some (entry p),idle) else none
  | .loop _ p,some s,h => redirect some (some (none,idle)) (rule p s h)

inductive Trace (r : Rule R A S) : S → Stacks R A → ℕ → Stacks R A → Prop where
  | done {q s} : r q (heads s)=none → Trace r q s 0 s
  | step {q t e s n u} : r q (heads s)=some (t,e) → Trace r t (change e s) n u →
      Trace r q s (n+1) u

theorem Trace.lift {r : Rule R A S} {v : Rule R A T} {q s n u} (h : Trace r q s n u) (f : S → T)
    (eq : ∀ i a, v (f i) a=redirect f none (r i a)) : Trace v (f q) s n u := by
  induction h with
  | done z => exact .done (by rw [eq,z]; rfl)
  | step z _ ih => exact .step (by rw [eq,z]; rfl) ih

theorem Trace.bind {r : Rule R A S} {v : Rule R A T} {q s n u} (h : Trace r q s n u)
    (f : S → T) (endAt : T) (eq : ∀ i a, v (f i) a=redirect f (some (endAt,idle)) (r i a))
    {m w} (later : Trace v endAt u m w) : Trace v (f q) s (n+1+m) w := by
  induction h with
  | done z => simpa only [Nat.zero_add,Nat.add_comm 1] using
      Trace.step (q:=f _) (s:=_) (by rw [eq,z]; rfl) later
  | @step q t e s n u z h ih =>
    have out := Trace.step (r := v) (q := f q) (t := f t) (e := e) (s := s)
      (by rw [eq, z]; rfl) (ih later)
    convert out using 1 <;> omega

theorem compile {p : Cmd R A} {s n u} (h : Exec p s n u) : Trace (rule p) (entry p) s n u := by
  induction h with
  | skip => exact .done rfl
  | edit => exact .step rfl (.done rfl)
  | @seq p q s t u n m _ _ left right =>
    exact left.bind Sum.inl (.inr (entry q)) (fun _ _ => rfl) (right.lift Sum.inr (fun _ _ => rfl))
  | @whenTrue g p q s n u test _ run =>
    exact Trace.step (t := some (.inl (entry p))) (e := idle)
      (by simp [rule, entry, test]; rfl) (run.lift (some ∘ Sum.inl) (fun _ _ => rfl))
  | @whenFalse g p q s n u test _ run =>
    exact Trace.step (t := some (.inr (entry q))) (e := idle)
      (by simp [rule, entry, test]; rfl) (run.lift (some ∘ Sum.inr) (fun _ _ => rfl))
  | loopFalse g => exact .done (by simp [rule,entry,g])
  | @loopTrue g p s t u n m eq _ _ body next =>
    have inside := body.bind some (none : PC (.loop g p)) (fun _ _ => rfl) next
    have start := Trace.step (r := rule (.loop g p)) (q := entry (.loop g p))
      (s := s) (t := some (entry p)) (e := idle) (by simp [rule, entry, eq]) inside
    convert start using 1 <;> omega

def table (p : Cmd R A) (finish : Heads R A → Word) : Table (PC p) R A := fun q h =>
  match rule p q h with | none => .stop (finish h) | some (s,e) => .move s e

theorem native {p : Cmd R A} (finish : Heads R A → Word) {q s n u} (h : Trace (rule p) q s n u) :
    ∃ y, Moves (table p finish) n ⟨q,s⟩ y ∧ next (table p finish) y=.inr (finish (heads u)) := by
  induction h with
  | @done q s eq =>
    refine ⟨_, .refl _, ?_⟩
    change rule p q (fun r => (s r).head?) = none at eq
    simp [next, table, eq]
    rfl
  | @step q t e s n u eq _ ih =>
    obtain ⟨y,path,done⟩ := ih
    refine ⟨y, .step ?_ path, done⟩
    change rule p q (fun r => (s r).head?) = some (t, e) at eq
    simp [next, table, eq]
    rfl

theorem writer [Fintype R] [Fintype A] (rs : List R) (covers : ∀r,r∈rs) (p : Cmd R A)
    (finish : Heads R A → Word) (input : I → Stacks R A) (out : I → Word) (C d : ℕ)
    (run : ∀i, ∃ n u, n ≤ C*((raw rs ⟨entry p,input i⟩).length+1)^d ∧
      Exec p (input i) n u ∧ finish (heads u)=out i) :
    PolynomialWriter (fun i => code rs ⟨entry p,input i⟩) out := by
  apply compile_poly rs covers (table p finish) C d
  intro i
  obtain ⟨n,u,b,e,f⟩ := run i
  obtain ⟨y,h,done⟩ := native finish (compile e)
  exact ⟨n,y,b,h,by simpa only [f] using done⟩

end IsohedralPolycube.StackProgram
