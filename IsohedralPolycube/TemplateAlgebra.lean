module

public import IsohedralPolycube.TemplateProgram

@[expose] public section

namespace IsohedralPolycube.TemplateProgram

open BlockLoops SymbolSweep

def Observe.constant {A B} (b : B) : Observe A B := ⟨Unit,inferInstance,(),fun _ _ => (),fun _ => b⟩

def Observe.map {A B C} (f : Observe A B) (g : B → C) : Observe A C :=
  ⟨f.State,f.finite,f.init,f.move,g ∘ f.read⟩

@[simp] theorem Observe.map_apply {A B C} (f : Observe A B) (g : B → C) (xs : List A) :
    (f.map g).apply xs = g (f.apply xs) := rfl

private theorem rows_pull {A B} (f : A → B) (l xs : List A) :
    (rowsFrom l xs).map (List.map (fun a => (f a.1,a.2))) = rowsFrom (l.map f) (xs.map f) := by
  induction xs generalizing l with
  | nil => simp [rowsFrom]
  | cons a xs ih => simp [rowsFrom,List.map_append,List.map_map,Function.comp_def,ih]

def Program.pull {A B n} (f : A → B) : Program B n → Program A n
  | .emit e => .emit (e.comap f)
  | @Program.loop _ _ K _ guard ps => .loop K (guard.comap (fun a => (f a.1,a.2)))
      (fun k => (ps k).pull (fun a => (f a.1,a.2)))

theorem Program.pull_run {A B n} (f : A → B) (p : Program B n) (xs : List A) :
    (p.pull f).run xs = p.run (xs.map f) := by
  induction p generalizing A with
  | emit => simp [Program.pull,Program.run]
  | loop K g p ih =>
    simp only [Program.pull,Program.run,Observe.comap_apply,ih]
    have eq := rows_pull f [] xs
    change (rowsFrom [] xs).flatMap _ = (rowsFrom [] (xs.map f)).flatMap _
    rw [← show (rowsFrom [] xs).map (List.map fun z => (f z.1,z.2)) =
      rowsFrom [] (xs.map f) from eq]
    simp [List.flatMap_map,Function.comp_def]

def empty {A : Type} : (n : ℕ) → Program A n
  | 0 => .emit (.constant [])
  | n+1 => .loop Unit (.constant ()) (fun _ => empty n)

private theorem empty_run {A} (n : ℕ) (xs : List A) : (empty n).run xs = [] := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp [empty,Program.run,ih]

/-- The two leftmost positions route concatenated subprograms. They are
always available because the raw finite-alphabet input is framed by two
sentinels. Inner marking leaves these source positions in place. -/
private inductive Arm where | first | second | skip
  deriving DecidableEq

private instance : Fintype Arm :=
  ⟨{.first, .second, .skip}, by intro arm; cases arm <;> simp⟩

private def arm {A} : Observe (A×Bool) Arm :=
  ⟨Bool×Bool,inferInstance,(false,false),fun a s => (a.2,s.1),
    fun s => if s.1 then .first else if s.2 then .second else .skip⟩

private def selectTwo {A n} (f g : Program A n) : Program A (n+1) :=
  .loop Arm arm (fun
    | .first => f.pull Prod.fst
    | .second => g.pull Prod.fst
    | .skip => empty n)

private theorem plain_arm {A} (a b : A) (xs : List (A×Bool)) (x y : Bool) :
    arm.apply ((a,x)::(b,y)::xs) =
      if x then Arm.first else if y then .second else .skip := rfl

private theorem marked_sweep {A n} (f g : Program A n) (pre : List A) (r : List A)
    (long : 2 ≤ pre.length) :
    (rowsFrom pre r).flatMap (fun y => (match arm.apply y with
      | .first => f.pull Prod.fst
      | .second => g.pull Prod.fst
      | .skip => empty n).run y) = [] := by
  induction r generalizing pre with
  | nil => simp [rowsFrom]
  | cons a r ih =>
    have hl : 2≤(pre++[a]).length := by simp; omega
    have h := ih (pre++[a]) hl
    rcases pre with _ | ⟨x,pre⟩
    · simp at long
    rcases pre with _ | ⟨y,pre⟩
    · simp at long
    simpa [rowsFrom,List.flatMap_cons,plain_arm,empty_run] using h

private theorem choose_run {A n} (f g : Program A n) (xs : List A) (long : 2≤xs.length) :
    (selectTwo f g).run xs = f.run xs ++ g.run xs := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at long
  rcases xs with _ | ⟨b,xs⟩
  · simp at long
  have tail := marked_sweep f g [a,b] xs (Nat.le_refl 2)
  simp only [selectTwo, Program.run, rows, rowsFrom, List.flatMap_cons, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, plain_arm, Bool.false_eq_true,
    ite_true, ite_false]
  rw [tail]
  simp [Program.pull_run, List.map_map, Function.comp_def]

private def pad {A n} (p : Program A n) : (d : ℕ) → Program A (n+d)
  | 0 => p
  | d+1 => selectTwo (pad p d) (empty (n+d))

private theorem pad_run {A n} (p : Program A n) (d : ℕ) (xs : List A) (long : 2≤xs.length) :
    (pad p d).run xs = p.run xs := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pad, choose_run _ _ _ long, ih]
    have h : (empty (A := A) (n + d)).run xs = [] := empty_run (n + d) xs
    rw [h, List.append_nil]

/-- A function on binary-encoded finite-alphabet input is specified by
one fixed program on words with two reserved sentinel positions. -/
def Printable {A : Type} (f : List A → Word) : Prop :=
  ∃ (n : ℕ) (p : Program A n), ∀ xs, 2≤xs.length → p.run xs = f xs

theorem Printable.observe {A} (r : Observe A Word) : Printable r.apply :=
  ⟨0,.emit r,fun _ _ => rfl⟩

theorem Printable.constant {A} (w : Word) : Printable (fun _ : List A => w) :=
  Printable.observe (.constant w)

theorem Printable.pull {A B} (g : A → B) {f : List B → Word} (h : Printable f) :
    Printable (fun xs => f (xs.map g)) := by
  obtain ⟨n,p,h⟩ := h
  exact ⟨n,p.pull g,fun xs hx => (p.pull_run g xs).trans (h _ (by simpa using hx))⟩

theorem Printable.append {A} {f g : List A → Word} (hf : Printable f) (hg : Printable g) :
    Printable (fun xs => f xs ++ g xs) := by
  obtain ⟨n,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  let q' : Program A (n+m) := Nat.add_comm m n ▸ pad q n
  have transfer {i j : ℕ} (e : i=j) (t : Program A i) (xs : List A) :
      (e ▸ t : Program A j).run xs = t.run xs := by cases e; rfl
  have same (xs : List A) (long : 2≤xs.length) : q'.run xs = q.run xs :=
    (transfer (Nat.add_comm m n) (pad q n) xs).trans (pad_run q n xs long)
  refine ⟨n+m+1,selectTwo (pad p m) q',fun xs long => ?_⟩
  rw [choose_run _ _ _ long,pad_run _ _ _ long,same _ long,hp _ long,hq _ long]

theorem Printable.each {A} {f : List (A×Bool) → Word} (hf : Printable f) :
    Printable (fun xs : List A => (rows xs).flatMap f) := by
  obtain ⟨n,p,h⟩ := hf
  refine ⟨n+1,.loop Unit (.constant ()) (fun _ => p),fun xs hx => ?_⟩
  apply List.flatMap_congr
  intro y hy
  have length := congrArg List.length (row_base [] xs y hy)
  exact h y (by simpa using (show 2≤(y.map Prod.fst).length from by simpa [length] using hx))

private noncomputable def guarded {A n} (test : Observe A Bool) (p : Program A n) : Program A n :=
  match p with
  | .emit e => .emit (select test (fun k => if k then e else .constant []))
  | @Program.loop _ _ K _ branch f =>
    let g := select (test.comap Prod.fst) (fun want =>
      if want then branch.map some else .constant none)
    .loop (Option K) g (fun | none => empty _ | some k => f k)

private theorem guarded_run {A n} (test : Observe A Bool) (p : Program A n) (xs : List A) :
    (guarded test p).run xs = if test.apply xs then p.run xs else [] := by
  cases p with
  | emit e =>
    simp only [guarded,Program.run,select_apply]
    cases test.apply xs <;> rfl
  | loop K branch f =>
    have projected (y) (hy : y ∈ rows xs) : y.map Prod.fst = xs := by
      simpa [rows] using row_base [] xs y hy
    cases ht : test.apply xs with
    | false =>
      simp only [guarded,Program.run,ht,Bool.false_eq_true,ite_false]
      rw [← show (rows xs).flatMap (fun _ => ([] : Word))=[] by simp]
      apply List.flatMap_congr
      intro y hy
      rw [select_apply, Observe.comap_apply, projected y hy, ht]
      change (empty _).run y = []
      exact empty_run _ _
    | true =>
      simp only [guarded,Program.run,ht,ite_true]
      apply List.flatMap_congr
      intro y hy
      simp [select_apply,projected y hy,ht]

theorem Printable.guard {A} (test : Observe A Bool) {f : List A → Word} (h : Printable f) :
    Printable (fun xs => if test.apply xs then f xs else []) := by
  obtain ⟨n,p,h⟩ := h
  exact ⟨n,guarded test p,fun xs hx => by rw [guarded_run,h xs hx]⟩

/-- A fixed finite lookup may select a different guarded program per frame. -/
theorem Printable.chooseFinite {A K : Type} [Fintype K] (key : Observe A K)
    (f : K → List A → Word) (hf : ∀ k, Printable (f k)) :
    Printable (fun xs => f (key.apply xs) xs) := by
  classical
  let one (k : K) := fun xs => if key.apply xs=k then f k xs else []
  have single (k : K) : Printable (one k) := by
    simpa [one] using (hf k).guard (key.map (fun x => decide (x=k)))
  have many (ks : List K) : Printable (fun xs => ks.flatMap (fun k => one k xs)) := by
    induction ks with
    | nil => exact Printable.constant []
    | cons k ks ih => exact (single k).append ih
  have filtered (ks : List K) (xs : List A) :
      ks.flatMap (fun k => one k xs) = (ks.filter (fun k => decide (key.apply xs=k))).flatMap
        (fun k => f k xs) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons, ih]
      by_cases e : key.apply xs=k <;> simp [one,e]
  have singleton (ks : List K) (nodup : ks.Nodup) (k : K) :
      ks.filter (fun j => decide (k=j)) = if k∈ks then [k] else [] := by
    induction ks with
    | nil => simp
    | cons x xs ih =>
      have nd := List.nodup_cons.mp nodup
      by_cases e : k=x
      · subst x; simp [nd.1,ih nd.2]
      · simp [e,ih nd.2]
  have result (xs : List A) : Finset.univ.toList.flatMap (fun k => one k xs) = f (key.apply xs) xs := by
    rw [filtered,singleton _ Finset.univ.nodup_toList]
    simp
  simpa only [result] using many Finset.univ.toList

/-- Use a regular frame encoder and one fixed template to obtain a single
native writer on the original input. -/
theorem Printable.writer {I A : Type} [Fintype A] {f : List A → Word} (h : Printable f)
    (input : I → Word) (source : I → List A) (sentinels : ∀ i, 2 ≤ (source i).length)
    (prepare : PolynomialWriter input (fun i => encode (frame (source i)))) :
    PolynomialWriter input (fun i => f (source i)) := by
  obtain ⟨n,p,pf⟩ := h
  apply prepare.comp
  obtain ⟨m,C,d,run⟩ := program_writer p
  exact ⟨m,C,d,fun i => by simpa only [pf (source i) (sentinels i)] using run (source i)⟩

end IsohedralPolycube.TemplateProgram
