module

public import IsohedralPolycube.BlockLoops

@[expose] public section

namespace IsohedralPolycube.TemplateProgram

open SymbolSweep BlockLoops

/-- A finite right-to-left observation of an entire marked input block. -/
structure Observe (A B : Type) where
  State : Type
  finite : Fintype State
  init : State
  move : A → State → State
  read : State → B

attribute [instance] Observe.finite

def Observe.apply {A B} (f : Observe A B) (xs : List A) := f.read (xs.foldr f.move f.init)

def Observe.comap {A B C} (f : Observe B C) (g : A → B) : Observe A C :=
  ⟨f.State,f.finite,f.init,fun x => f.move (g x),f.read⟩

@[simp] theorem Observe.comap_apply {A B C} (f : Observe B C) (g : A → B) (xs : List A) :
    (f.comap g).apply xs = f.apply (xs.map g) := by simp [Observe.apply,Observe.comap,List.foldr_map]

/-- Evaluate all finitely many branches in parallel and select the
result by a finite whole-block observation. -/
noncomputable def select {A B K} [Fintype K] (tag : Observe A K) (f : K → Observe A B) : Observe A B where
  State := tag.State × (∀ k, (f k).State)
  finite := by classical infer_instance
  init := (tag.init,fun k => (f k).init)
  move a s := (tag.move a s.1,fun k => (f k).move a (s.2 k))
  read s := (f (tag.read s.1)).read (s.2 (tag.read s.1))

theorem select_apply {A B K} [Fintype K] (tag : Observe A K) (f : K → Observe A B)
    (xs : List A) : (select tag f).apply xs = (f (tag.apply xs)).apply xs := by
  have h : xs.foldr (select tag f).move (select tag f).init =
      (xs.foldr tag.move tag.init,fun k => xs.foldr (f k).move (f k).init) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.foldr_cons,ih]; rfl
  simp only [Observe.apply,h]
  rfl

/-- The loop depth is part of the fixed program. At each nested loop it
marks one input position and chooses a continuation by a finite guard. -/
inductive Program : Type → ℕ → Type 1 where
  | emit {A} (out : Observe A Word) : Program A 0
  | loop {A n} (K : Type) [Fintype K] (test : Observe (A × Bool) K)
      (next : K → Program (A × Bool) n) : Program A (n+1)

def Program.run {A n} : Program A n → List A → Word
  | .emit e,xs => e.apply xs
  | @Program.loop _ _ _ _ test f, xs => (rows xs).flatMap fun y => (f (test.apply y)).run y

def Letters : Type → ℕ → Type
  | A,0 => A
  | A,n+1 => Letters (A×Bool) n

instance lettersFinite (A : Type) [Fintype A] (n : ℕ) : Fintype (Letters A n) := by
  induction n generalizing A with
  | zero => exact inferInstanceAs (Fintype A)
  | succ n ih => exact ih (A×Bool)

def base {A} : (n : ℕ) → Letters A n → A
  | 0,x => x
  | n+1,x => (base n x).1

def expand {A : Type} : (n : ℕ) → List (List A) → List (List (Letters A n))
  | 0,xs => xs
  | n+1,xs => expand n (xs.flatMap rows)

private theorem expand_append {A} (n : ℕ) (xs ys : List (List A)) :
    expand n (xs++ys) = expand n xs ++ expand n ys := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    simp only [expand, List.flatMap_append, ih]
    rfl

private theorem expand_families {A} (n : ℕ) (xs : List (List A)) :
    expand n xs = xs.flatMap (fun x => expand n [x]) := by
  have nil (k : ℕ) {B : Type} : expand k ([] : List (List B)) = [] := by
    induction k generalizing B with
    | zero => rfl
    | succ k ih => exact ih
  induction xs with
  | nil => exact nil n
  | cons x xs ih =>
    calc
      expand n (x::xs) = expand n [x] ++ expand n xs := expand_append n [x] xs
      _ = _ := by rw [ih,List.flatMap_cons]

theorem row_base {A} (pre xs : List A) (r : List (A×Bool)) (h : r ∈ rowsFrom pre xs) :
    r.map Prod.fst = pre ++ xs := by
  induction xs generalizing pre with
  | nil => simp [rowsFrom] at h
  | cons a xs ih =>
    rw [rowsFrom,List.mem_cons] at h
    rcases h with rfl | h
    · simp [List.map_append,List.map_map,Function.comp_def]
    · simpa [List.append_assoc] using ih (pre++[a]) h

private theorem keep_base {A} (n : ℕ) (xs : List A) (r : List (Letters A n))
    (h : r ∈ expand n [xs]) : r.map (base n) = xs := by
  induction n generalizing A with
  | zero =>
    change r ∈ [xs] at h
    have hr := List.mem_singleton.mp h
    rw [hr]
    change List.map id xs = xs
    simp
  | succ n ih =>
    change List (Letters (A × Bool) n) at r
    change r ∈ expand n ([xs].flatMap rows) at h
    rw [expand_families] at h
    obtain ⟨y,hy,hr⟩ := List.mem_flatMap.mp h
    have e := ih y r hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rows] at hy
    have r₀ := row_base [] xs y hy
    change List.map (Prod.fst ∘ base (A := A × Bool) n) (r : List (Letters (A × Bool) n)) = _
    erw [← List.map_map]
    exact (congrArg (List.map Prod.fst) e).trans (by simpa only [List.nil_append] using r₀)

private noncomputable def compile : {A : Type} → {n : ℕ} → Program A n → Observe (Letters A n) Word
  | _, _, .emit e => e
  | _, _, @Program.loop A n K _ test f =>
    select (K := K) (test.comap (base n)) (fun k => @compile (A × Bool) n (f k))

private theorem compiled {A n} (prog : Program A n) (xs : List A) :
    (expand n [xs]).flatMap (compile prog).apply = prog.run xs := by
  induction prog with
  | emit out =>
    change out.apply xs ++ [] = out.apply xs
    simp
  | @loop A n K _ test f ih =>
    change (expand n ([xs].flatMap rows)).flatMap _ = _
    rw [expand_families]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Program.run]
    erw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro y hy
    calc
      _ = (expand n [y]).flatMap (compile (f (test.apply y))).apply := by
        apply List.flatMap_congr
        intro z hz
        simp only [compile]
        have h := select_apply (test.comap (base (A := A × Bool) n))
          (fun k => compile (f k)) z
        rw [Observe.comap_apply, keep_base n y z hz] at h
        exact h
      _ = _ := ih (test.apply y) y

private theorem expand_writer {A : Type} [Fintype A] (n : ℕ) :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => encode (frames (expand n xs))) := by
  induction n generalizing A with
  | zero => exact (TapeFraming.prefix_writer []).pull _
  | succ n ih =>
    exact (nested_writer (A := A)).comp ((ih (A := A×Bool)).pull fun xs : List (List A) => xs.flatMap rows)

/-- Run the same finite-depth guarded program independently on a stream of
variable-size blocks. The nested sweeps reset at every frame delimiter. -/
theorem program_blocks_writer {A : Type} [Fintype A] {n} (prog : Program A n) :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => xs.flatMap prog.run) := by
  let leaf := compile prog
  let skip : SymbolSweep.Program Unit (Letters A n × leaf.State) := fun _ _ => ((),[])
  have empty (xs : List (Letters A n × leaf.State)) : eval skip () xs = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [eval,skip,ih]
  have rendered : render leaf.move leaf.init leaf.read skip () = leaf.apply := by
    funext xs
    unfold render Observe.apply
    rw [empty, List.append_nil]
  have h := (expand_writer (A := A) n).comp
    ((render_writer leaf.move leaf.init leaf.read skip ()).pull (expand n))
  obtain ⟨m,C,e,run⟩ := h
  refine ⟨m,C,e,fun xs => ?_⟩
  have out : (expand n xs).flatMap (render leaf.move leaf.init leaf.read skip ()) =
      xs.flatMap prog.run := by
    rw [expand_families,List.flatMap_assoc]
    apply List.flatMap_congr
    intro x _
    rw [rendered]
    exact compiled prog x
  simpa only [out] using run xs

/-- Compile an entire guarded loop program to one polynomial binary tape
machine. Its number of nested loops and all finite controls are uniform
over inputs. Empty inputs and empty emissions are included. -/
theorem program_writer {A : Type} [Fintype A] {n} (prog : Program A n) :
    PolynomialWriter (fun xs : List A => encode (frame xs)) prog.run := by
  let leaf := compile prog
  let skip : SymbolSweep.Program Unit (Letters A n × leaf.State) := fun _ _ => ((),[])
  have empty (xs : List (Letters A n × leaf.State)) : eval skip () xs = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [eval,skip,ih]
  have rendered : render leaf.move leaf.init leaf.read skip () = leaf.apply := by
    funext xs
    unfold render Observe.apply
    rw [empty, List.append_nil]
  have h := ((expand_writer (A := A) n).pull (fun xs : List A => [xs])).comp
    ((render_writer leaf.move leaf.init leaf.read skip ()).pull (fun xs : List A => expand n [xs]))
  have finish (xs : List A) : (expand n [xs]).flatMap leaf.apply = prog.run xs := compiled prog xs
  simpa only [frames, List.flatMap_cons, List.flatMap_nil, List.append_nil, rendered, finish] using h

end IsohedralPolycube.TemplateProgram
