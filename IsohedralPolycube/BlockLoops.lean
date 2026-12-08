module

public import IsohedralPolycube.MarkedCopies

@[expose] public section

namespace IsohedralPolycube.BlockLoops

open SymbolSweep MarkedCopies

/-- Mark each position in turn, rebuilding the whole enclosing block. -/
def rowsFrom {A : Type} (l : List A) : List A → List (List (A × Bool))
  | [] => []
  | a::r => (l.map (fun x => (x,false)) ++ (a,true) :: r.map (fun x => (x,false))) ::
      rowsFrom (l++[a]) r
termination_by r => r.length

def rows {A : Type} (xs : List A) := rowsFrom [] xs

private abbrev S (A : Type) := Mark (Option A)
private abbrev P (A : Type) := A × Bool

private def look {A} : S A → Bool → Bool
  | .data (some _) flag, state => flag || state
  | _,_ => false

private noncomputable def scan {A} [Fintype A] : SymbolSweep.Program Bool (S A × Bool)
  | _,(.boundary,_) => (false,[])
  | _,(.data none _,future) => (false,if future then glyph (none : Option (P A)) else [])
  | past,(.data (some a) hit,future) =>
    (past||hit,if past||hit||future then glyph (some (a,hit)) else [])

private def vals {A} (xs : List (P A)) : List (S A) := xs.map fun p => .data (some p.1) p.2
private def chunk {A} (boundary : Bool) (xs : List (P A)) : List (S A) := .data none boundary :: vals xs
private def flag {A} (xs : List (P A)) := xs.any Prod.snd
private def chosen {A} (xs : List (P A)) : List (Option (P A)) := if flag xs then frame xs else []

private theorem suffix_append {A R} (p : A → R → R) (r : R) (xs ys : List A) :
    suffixes p r (xs++ys) = suffixes p (ys.foldr p r) xs ++ suffixes p r ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [suffixes,List.foldr_append,ih]

private theorem right_flags {A} (xs : List (P A)) : (vals xs).foldr look false = flag xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    simpa [vals,look,flag] using congrArg (fun v => b || v) ih

private theorem body_scan {A} [Fintype A] (xs : List (P A)) (s : Bool)
    (tail : List (S A × Bool)) :
    eval scan s (suffixes look false (vals xs) ++ tail) =
      (if s||flag xs then encode (xs.map some) else []) ++ eval scan (s||flag xs) tail := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    change eval scan s (suffixes look false (Mark.data (some a) b :: vals xs) ++ tail) = _
    simp only [suffixes, List.cons_append, eval, scan, right_flags, ih]
    rw [show flag ((a,b) :: xs) = (b || flag xs) from rfl]
    cases s <;> cases b <;> cases hf : flag xs <;>
      simp [hf, encode, List.flatMap_cons]

private theorem chunk_scan {A} [Fintype A] (z : Bool) (xs : List (P A))
    (s : Bool) (tail : List (S A × Bool)) :
    eval scan s (suffixes look false (chunk z xs) ++ tail) =
      encode (chosen xs) ++ eval scan (flag xs) tail := by
  simp only [chunk,suffixes,List.cons_append,eval,scan,right_flags,body_scan,Bool.false_or]
  cases h : flag xs <;> simp [h,chosen,frame,encode,List.flatMap_cons]

private def chunkList {A} (ps : List (Bool × List (P A))) : List (S A) :=
  ps.flatMap fun v => chunk v.1 v.2
private def selected {A} (ps : List (Bool × List (P A))) : List (Option (P A)) :=
  ps.flatMap fun v => chosen v.2

private theorem list_fold {A} (ps : List (Bool × List (P A))) :
    (chunkList ps).foldr look false = false := by
  cases ps with
  | nil => rfl
  | cons p ps => rfl

private theorem chunk_list {A} [Fintype A] (ps : List (Bool × List (P A)))
    (s : Bool) (tail : List (S A × Bool)) (ignore : ∀ state, eval scan state tail = eval scan false tail) :
    eval scan s (suffixes look false (chunkList ps) ++ tail) =
      encode (selected ps) ++ eval scan false tail := by
  induction ps generalizing s with
  | nil => exact ignore s
  | cons p ps ih =>
    change eval scan s (suffixes look false (chunk p.1 p.2 ++ chunkList ps) ++ tail) = _
    rw [suffix_append,list_fold,List.append_assoc,chunk_scan,ih]
    simp [selected,encode,List.flatMap_cons,List.flatMap_append,List.append_assoc]

private def plain {A} (xs : List A) := xs.map fun a => (a,false)
private def plainBlocks {A} (ps : List (List A)) : List (Bool × List (P A)) :=
  ps.map fun xs => (false,plain xs)

private theorem flag_plain {A} (xs : List A) : flag (plain xs) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [flag,plain] using ih

private theorem ordinary {A} (ps : List (List A)) :
    chunkList (plainBlocks ps) = (frames ps).map (fun x => Mark.data x false) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change chunk false (plain p) ++ chunkList (plainBlocks ps) = _
    rw [ih]
    simp [frames, frame, chunk, plain, vals, List.flatMap_cons, List.map_append,
      List.map_map, Function.comp_def]

private theorem ignored {A} (ps : List (List A)) : selected (plainBlocks ps) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [selected,plainBlocks,chosen,flag_plain,List.flatMap_cons] at *

private theorem selected_one {A} (before after : List (List A)) (f : Bool) (ws : List (P A)) :
    selected (plainBlocks before ++ (f,ws)::plainBlocks after) = chosen ws := by
  simp only [selected,List.flatMap_append,List.flatMap_cons]
  change selected (plainBlocks before) ++ (chosen ws ++ selected (plainBlocks after)) = _
  simp [ignored]

/-- Each outer block starts a fresh finite-state scan. The continuation
begins at the next outer boundary or at the end of the input. -/
private def restOK {A} [Fintype A] (rest : List (S A)) : Prop :=
  rest.foldr look false = false ∧
  ∀ s, eval scan s (suffixes look false rest) = eval scan false (suffixes look false rest)

private theorem rest_nil {A} [Fintype A] : restOK ([] : List (S A)) := ⟨rfl,fun _ => rfl⟩
private theorem rest_cons {A} [Fintype A] (xs : List (S A)) : restOK (.boundary::xs) := ⟨rfl,fun _ => rfl⟩
private theorem rest_blocks {A} [Fintype A] (l r : List (Option A)) :
    restOK (blocksFrom l r) := by
  cases r with
  | nil => simpa [blocksFrom] using (rest_nil (A := A))
  | cons a r =>
    rw [blocksFrom]
    exact rest_cons _

private theorem select_group {A} [Fintype A] (ps : List (Bool × List (P A))) (rest : List (S A))
    (good : restOK rest) : eval scan false (suffixes look false (.boundary::(chunkList ps++rest))) =
      encode (selected ps) ++ eval scan false (suffixes look false rest) := by
  change [] ++ eval scan false (suffixes look false (chunkList ps++rest)) = _
  rw [List.nil_append,suffix_append,good.1,chunk_list _ _ _ good.2]

private theorem inside {A} [Fintype A] (before after : List (List A)) (pre r : List A) :
    eval scan false (suffixes look false (blocksFrom
      (frames before ++ none :: pre.map some) (r.map some ++ frames after))) =
    encode (frames (rowsFrom pre r)) ++ eval scan false (suffixes look false
      (blocksFrom (frames before ++ frame (pre++r)) (frames after))) := by
  induction r generalizing pre with
  | nil => simp [rowsFrom,frames,encode,frame]
  | cons a r ih =>
    let marked := plain pre ++ (a,true)::plain r
    let ps := plainBlocks before ++ (false,marked)::plainBlocks after
    let left := frames before ++ none :: pre.map some
    let right := r.map some ++ frames after
    let tail := blocksFrom (left++[some a]) right
    have chunks : chunkList ps =
        chunkList (plainBlocks before) ++ (chunk false marked ++ chunkList (plainBlocks after)) := by
      simp [ps, chunkList, List.flatMap_append, List.flatMap_cons]
    have eq : block left (some a) right = .boundary :: chunkList ps := by
      rw [chunks, ordinary, ordinary]
      simp [left, right, block, chunk, vals, marked, plain, List.map_append, List.map_map,
        Function.comp_def, List.append_assoc]
    have sel : selected ps = frame marked := by
      simp [ps,selected_one,chosen,marked,flag,plain,List.any_append]
    have h := select_group ps tail (rest_blocks _ _)
    rw [sel,← show block left (some a) right ++ tail = .boundary::(chunkList ps++tail) by rw [eq]; rfl] at h
    have next := ih (pre++[a])
    simp only [blocksFrom,List.map_cons,List.cons_append]
    convert h.trans (congrArg (fun y => encode (frame marked)++y)
      (show eval scan false (suffixes look false tail) = _ by
        simpa [tail,left,right,frame,List.map_append,List.append_assoc] using next)) using 1 <;>
      simp [rowsFrom,marked,plain,frame,frames,encode,List.flatMap_cons,List.flatMap_append,List.append_assoc]

private theorem across {A} [Fintype A] (before rest : List (List A)) :
    eval scan false (suffixes look false (blocksFrom (frames before) (frames rest))) =
    encode (frames (rest.flatMap rows)) := by
  induction rest generalizing before with
  | nil => simp [frames, blocksFrom, eval, encode, suffixes]
  | cons w ws ih =>
    let ps := plainBlocks before ++ (true,plain w)::plainBlocks ws
    let tail := blocksFrom (frames before++[none]) (w.map some++frames ws)
    have chunks : chunkList ps =
        chunkList (plainBlocks before) ++ (chunk true (plain w) ++ chunkList (plainBlocks ws)) := by
      simp [ps, chunkList, List.flatMap_append, List.flatMap_cons]
    have eq : block (frames before) none (w.map some++frames ws) = .boundary :: chunkList ps := by
      rw [chunks, ordinary, ordinary]
      simp [block, chunk, vals, plain, List.map_append, List.map_map, Function.comp_def]
    have sel : selected ps = [] := by simp [ps,selected_one,chosen,flag_plain]
    have h := select_group ps tail (rest_blocks _ _)
    rw [sel,← show block (frames before) none (w.map some++frames ws) ++ tail =
        .boundary::(chunkList ps++tail) by rw [eq]; rfl] at h
    have q := inside before ws [] w
    have r := ih (before++[w])
    rw [show frames (w::ws) = none :: (w.map some ++ frames ws) by
      simp [frames, frame, List.flatMap_cons]]
    rw [blocksFrom]
    change eval scan false (suffixes look false (block (frames before) none (w.map some++frames ws) ++ tail)) = _
    calc
      _ = eval scan false (suffixes look false tail) := by simpa [encode] using h
      _ = _ := by
        simpa [tail,rows,frames,frame,encode,List.flatMap_append,List.flatMap_cons,List.append_assoc] using
          q.trans (congrArg (fun y => encode (frames (rowsFrom [] w)) ++ y)
            (show eval scan false (suffixes look false (blocksFrom (frames before ++ frame w) (frames ws))) =
              encode (frames (ws.flatMap rows)) by
              simpa [frames,List.flatMap_append] using r))

/-- One more nested loop over input positions, applied inside every
previously generated block. The enclosing block order is preserved. -/
theorem nested_writer {A : Type} [Fintype A] :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => encode (frames (xs.flatMap rows))) := by
  apply ((marked_writer (A := Option A)).pull frames).comp
  obtain ⟨m,C,d,h⟩ := bidirectional_writer (look (A := A)) false scan false
  refine ⟨m,C,d,fun xs => ?_⟩
  have eq : eval scan false (suffixes look false (copies (frames xs))) =
      encode (frames (xs.flatMap rows)) := by simpa [copies,frames] using across [] xs
  simpa only [eq] using h (copies (frames xs))

/-- After depth d each source letter carries d distinct occurrence flags.
The same physical positions may be selected in multiple loops. -/
def Alphabet (A : Type) : ℕ → Type
  | 0 => A
  | n+1 => Alphabet A n × Bool

instance {A : Type} [Fintype A] (n : ℕ) : Fintype (Alphabet A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype A)
  | succ n ih =>
    letI : Fintype (Alphabet A n) := ih
    exact inferInstanceAs (Fintype (Alphabet A n × Bool))

def tuples {A : Type} (xs : List (List A)) : (n : ℕ) → List (List (Alphabet A n))
  | 0 => xs
  | n+1 => (tuples xs n).flatMap rows

theorem tuples_writer {A : Type} [Fintype A] (n : ℕ) :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => encode (frames (tuples xs n))) := by
  induction n with
  | zero => exact (TapeFraming.prefix_writer []).pull _
  | succ n ih => exact ih.comp ((nested_writer (A := Alphabet A n)).pull fun xs => tuples xs n)

private noncomputable def wrap {Q R A} (q : Q) (openBlock : R → Word)
    (p : Program Q (A × R)) : Program Q (Option A × R)
  | _,(none,v) => (q,openBlock v)
  | s,(some a,v) => p s (a,v)

private def rightStep {A R} (p : A → R → R) (r : R) : Option A → R → R
  | none,_ => r
  | some x,q => p x q

def render {Q R A} (right : A → R → R) (r : R) (openBlock : R → Word)
    (p : Program Q (A × R)) (q : Q) (xs : List A) :=
  openBlock (xs.foldr right r) ++ eval p q (suffixes right r xs)

private theorem wrapped {Q R A} (right : A → R → R) (r : R) (openBlock : R → Word)
    (p : Program Q (A × R)) (q s : Q) (w : List A) (tail : List (Option A × R))
    (e : Word) (h : ∀ s, eval (wrap q openBlock p) s tail = e) :
    eval (wrap q openBlock p) s (suffixes (rightStep right r) r (w.map some) ++ tail) =
      eval p s (suffixes right r w) ++ e := by
  have count (xs : List A) :
      (xs.map some).foldr (rightStep right r) r = xs.foldr right r := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [rightStep,ih]
  induction w generalizing s with
  | nil => exact h s
  | cons a w ih => simp [suffixes,eval,wrap,count,ih,List.append_assoc]

theorem render_writer {Q R A : Type} [Fintype A] [Fintype Q] [Fintype R]
    (right : A → R → R) (r : R) (openBlock : R → Word) (p : Program Q (A × R)) (q : Q) :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => xs.flatMap (render right r openBlock p q)) := by
  let endStep := rightStep right r
  let step := wrap q openBlock p
  have h (xs : List (List A)) (s : Q) :
      eval step s (suffixes endStep r (frames xs)) = xs.flatMap (render right r openBlock p q) := by
    induction xs generalizing s with
    | nil => rfl
    | cons w ws ih =>
      have reset : (frames ws).foldr endStep r = r := by cases ws <;> rfl
      have vals (v : List A) : (v.map some).foldr endStep r = v.foldr right r := by
        induction v with
        | nil => rfl
        | cons a v ih => simpa [endStep,rightStep] using congrArg (right a) ih
      change eval step s (suffixes endStep r (none::(w.map some++frames ws))) = _
      simp only [suffixes,eval,step,wrap,List.foldr_append,reset,vals,List.flatMap_cons,render]
      rw [suffix_append,reset,wrapped right r openBlock p q q w _ _ (fun t => ih t)]
      simp [List.append_assoc]
  obtain ⟨m,C,d,hm⟩ := bidirectional_writer endStep r step q
  exact ⟨m,C,d,fun xs => by simpa only [h] using hm (frames xs)⟩

/-- A fixed number of nested loops, followed by an arbitrary finite
left/right guard and output at each marked tuple. This is a single
polynomial-time writer on the original finite-alphabet binary tape. -/
theorem template_writer {Q R A : Type} [Fintype A] [Fintype Q] [Fintype R] (n : ℕ)
    (right : Alphabet A n → R → R) (r : R) (openBlock : R → Word)
    (p : Program Q (Alphabet A n × R)) (q : Q) :
    PolynomialWriter (fun xs : List (List A) => encode (frames xs))
      (fun xs => (tuples xs n).flatMap (render right r openBlock p q)) :=
  (tuples_writer n).comp ((render_writer right r openBlock p q).pull fun xs => tuples xs n)

end IsohedralPolycube.BlockLoops
