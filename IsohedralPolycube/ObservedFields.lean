module
public import IsohedralPolycube.PhysicalSource

@[expose] public section
noncomputable section
namespace IsohedralPolycube.ObservedFields
open TemplateProgram BlockLoops

/-- A scattered selection is identified by all its unmarked prefix and suffix
letters. This witness also deals with repeated glyphs in a field. -/
def mark {A} (l : List A) (a : A) (r : List A) :=
  l.map (fun x => (x,false)) ++ (a,true)::r.map (fun x => (x,false))

def flagMap {A B} (f : A → B) (p : A×Bool) := (f p.1,p.2)

@[simp] theorem mark_map {A B} (f : A → B) (l : List A) (a : A) (r : List A) :
    (mark l a r).map (flagMap f) = mark (l.map f) (f a) (r.map f) := by
  simp [mark,flagMap,List.map_append,List.map_map,Function.comp_def]

@[simp] theorem mark_base {A} (l : List A) (a : A) (r : List A) :
    (mark l a r).map Prod.fst = l++a::r := by
  simp [mark,List.map_append,List.map_map,Function.comp_def]

/-- Implement a left-to-right DFA with a finite monoid of right-to-left
continuations. No reversal of the machine tape is required. -/
def left {A B Q : Type} [Fintype Q] (step : Q → A → Q) (q : Q) (out : Q → B) : Observe A B := by
  classical
  exact ⟨Q→Q,inferInstance,id,fun a k => fun s => k (step s a),fun k => out (k q)⟩

theorem left_apply {A B Q : Type} [Fintype Q] (step : Q → A → Q) (q : Q) (out : Q → B)
    (xs : List A) : (left step q out).apply xs = out (xs.foldl step q) := by
  have h (s : Q) : (xs.foldr (fun a k => fun t => k (step t a)) id) s = xs.foldl step s := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => exact ih (step s a)
  exact congrArg out (h q)

def collect {A B Q : Type} (step : Q → A → Q) (get : Q → A → Option B) (q : Q) :
    List A → List B
  | [] => []
  | a::xs => (get q a).toList ++ collect step get (step q a) xs

def sampled {A B Q : Type} [Fintype Q] [Fintype B] (step : Q → A → Q)
    (get : Q → A → Option B) (q : Q) : Observe (A×Bool) (Option B) :=
  left (fun (s : Q × Option B) a => (step s.1 a.1,if a.2 then get s.1 a.1 else s.2))
    (q,none) Prod.snd

theorem sampled_mark {A B Q : Type} [Fintype Q] [Fintype B] (step : Q → A → Q)
    (get : Q → A → Option B) (q : Q) (l : List A) (a : A) (r : List A) :
    (sampled step get q).apply (mark l a r) = get (l.foldl step q) a := by
  let next := fun (s : Q × Option B) (a : A×Bool) =>
    (step s.1 a.1,if a.2 then get s.1 a.1 else s.2)
  have off (xs : List A) (s : Q × Option B) :
      (xs.map (fun x => (x,false))).foldl next s = (xs.foldl step s.1,s.2) := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => exact ih (step s.1 a,s.2)
  rw [sampled,left_apply]
  change ((mark l a r).foldl next (q,none)).2 = _
  simp [mark,List.foldl_append,off,next]

theorem collect_marks {A B Q : Type} [Fintype Q] [Fintype B] (step : Q → A → Q)
    (get : Q → A → Option B) (q : Q) (xs : List A) :
    (rows xs).filterMap (sampled step get q).apply = collect step get q xs := by
  have walk (l r : List A) :
      (rowsFrom l r).filterMap (sampled step get q).apply = collect step get (l.foldl step q) r := by
    induction r generalizing l with
    | nil => simp only [rowsFrom, List.filterMap_nil, collect]
    | cons a r ih =>
      rw [rowsFrom]
      change (mark l a r :: rowsFrom (l++[a]) r).filterMap _ = _
      simp only [List.filterMap_cons,sampled_mark,ih,List.foldl_append,List.foldl_cons,List.foldl_nil,collect]
      cases get (l.foldl step q) a <;> rfl
  exact walk [] xs

theorem collect_append {A B Q : Type} (step : Q → A → Q) (get : Q → A → Option B)
    (q : Q) (xs ys : List A) : collect step get q (xs++ys) =
    collect step get q xs ++ collect step get (xs.foldl step q) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp [collect,ih,List.append_assoc]

theorem collect_map {A B C Q : Type} (f : A → B) (step : Q → B → Q) (get : Q → B → Option C)
    (q : Q) (xs : List A) : collect (fun s a => step s (f a)) (fun s a => get s (f a)) q xs =
    collect step get q (xs.map f) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp only [collect,List.map_cons,ih]

def active {A} (read : A → PhysicalSource.Cell) (which : A → Bool) (s : Bool) (a : A) :=
  match read a with | .data .row => which a | _ => s

def digit (j : Axis) (s : Bool) : PhysicalSource.Cell → Option Bool
  | .data (.digit k b) => if s && k==j then some b else none
  | _ => none

def minusSign (j : Axis) (s : Bool) : PhysicalSource.Cell → Bool
  | .data (.sign k b) => s && k==j && b
  | _ => false

/-- The sign scan and the digit scan use the same active-row state. -/
def sign {A} (read : A → PhysicalSource.Cell) (which : A → Bool) (j : Axis) : Observe A Bool :=
  left (fun (s : Bool×Bool) a => (active read which s.1 a,s.2 || minusSign j s.1 (read a)))
    (false,false) Prod.snd

def digitsOf {A} (read : A → PhysicalSource.Cell) (which : A → Bool) (j : Axis) (xs : List A) :=
  collect (active read which) (fun s a => digit j s (read a)) false xs

end IsohedralPolycube.ObservedFields
