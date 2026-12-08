module

public import IsohedralPolycube.SymbolSweep
public import IsohedralPolycube.BoundedLoop

@[expose] public section
noncomputable section
open scoped Classical
namespace IsohedralPolycube.StackClock

open SymbolSweep

/-- Finite tables inspect the control and the top cell of each stack. A
transition pops at most one cell and prepends a table-specified word. -/
structure Config (Q R A : Type) where
  pc : Q
  stack : R → List A

structure Edit (A : Type) where
  pop : Bool
  put : List A

def Edit.apply (e : Edit A) (xs : List A) :=
  e.put ++ (if e.pop then xs.tail else xs)

inductive Action (Q R A : Type) where
  | stop (w : Word)
  | dump (r : R) (render : A → Word)
  | move (q : Q) (e : R → Edit A)

abbrev Heads (R A : Type) := R → Option A
abbrev Table (Q R A : Type) := Q → Heads R A → Action Q R A

def next (p : Table Q R A) (c : Config Q R A) : Sum (Config Q R A) Word :=
  match p c.pc (fun r => (c.stack r).head?) with
  | .stop w => .inr w
  | .dump r render => .inr ((c.stack r).flatMap render)
  | .move q e => .inl ⟨q,fun r => (e r).apply (c.stack r)⟩

inductive Cell (Q R A : Type) where
  | pc (q : Q)
  | bank (r : R)
  | data (r : R) (x : A)
  deriving Fintype

def block (r : R) (xs : List A) : List (Cell Q R A) :=
  .bank r :: xs.map (.data r)

def raw (rs : List R) (c : Config Q R A) :=
  Cell.pc c.pc :: rs.flatMap (fun r => block r (c.stack r))

def code [Fintype Q] [Fintype R] [Fintype A] (rs : List R) (c : Config Q R A) :=
  encode (raw rs c)

private def readHead [DecidableEq R] : Cell Q R A → Heads R A → Heads R A
  | .data r x,h => Function.update h r (some x)
  | _,h => h

private theorem fold_block [DecidableEq R] (r s : R) (xs : List A) (h : Heads R A) :
    ((block (Q := Q) r xs).foldr readHead h) s =
    if r=s then xs.head?.or (h s) else h s := by
  induction xs with
  | nil => simp [block,readHead]
  | cons a xs ih =>
    by_cases z : s=r
    · subst s; simp [block,readHead]
    · simpa [block,readHead,Function.update_of_ne z,Ne.symm z] using ih

private theorem heads [DecidableEq R] (rs : List R) (c : Config Q R A)
    (s : R) (h : Heads R A) :
    ((rs.flatMap (fun r => block (Q := Q) r (c.stack r))).foldr readHead h) s =
    if s∈rs then (c.stack s).head?.or (h s) else h s := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.foldr_append,fold_block,ih]
    by_cases z : r=s
    · subst r; cases (c.stack s).head? <;> simp
    · simp [z,Ne.symm z]

private inductive Control (Q R A : Type) where
  | init
  | silent
  | dump (q : Q) (h : Heads R A) (reading : Bool)
  | active (q : Q) (h : Heads R A) (skip : Bool)
  deriving Fintype

private def write [Fintype Q] [Fintype R] [Fintype A] (p : Table Q R A) :
    Program (Control Q R A) (Cell Q R A × Heads R A)
  | .init,(.pc q,h) =>
    match p q h with
    | .stop w => (.silent,true::w)
    | .dump _ _ => (.dump q h false,[true])
    | .move q' _ => (.active q h false,false::glyph (Cell.pc (R:=R) (A:=A) q'))
  | .active q h _,(.bank r,_) =>
    match p q h with
    | .stop _ | .dump _ _ => (.silent,[])
    | .move _ e => (.active q h (e r).pop,
        glyph (Cell.bank (Q:=Q) (A:=A) r) ++ encode ((e r).put.map (Cell.data (Q:=Q) r)))
  | .active q h skip,(.data r x,_) =>
    (.active q h false,if skip then [] else glyph (Cell.data (Q:=Q) r x))
  | .dump q h false,(.bank r,_) =>
    match p q h with
    | .dump k _ => (.dump q h (decide (r=k)),[])
    | _ => (.silent,[])
  | .dump q h true,(.bank _,_) => (.silent,[])
  | .dump q h reading,(.data _ x,_) =>
    match p q h with
    | .dump _ render => (.dump q h reading,if reading then render x else [])
    | _ => (.silent,[])
  | _,_ => (.silent,[])

private theorem silent [Fintype Q] [Fintype R] [Fintype A] (p : Table Q R A)
    (xs : List (Cell Q R A × Heads R A)) : eval (write p) .silent xs=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [eval,write,ih]

private theorem cells [Fintype Q] [Fintype R] [Fintype A] [DecidableEq R]
    (p : Table Q R A) (q : Q) (h : Heads R A) (r : R) (xs : List A)
    (tail : List (Cell Q R A)) (skip : Bool)
    (ignore : eval (write p) (.active q h true) (suffixes readHead (fun _ => none) tail) =
              eval (write p) (.active q h false) (suffixes readHead (fun _ => none) tail)) :
    eval (write p) (.active q h skip)
      (suffixes readHead (fun _ => none) (xs.map (Cell.data (Q:=Q) r) ++ tail)) =
    encode ((if skip then xs.tail else xs).map (Cell.data (Q:=Q) r)) ++
      eval (write p) (.active q h false) (suffixes readHead (fun _ => none) tail) := by
  induction xs generalizing skip with
  | nil => cases skip <;> simp [encode,ignore]
  | cons a xs ih =>
    cases skip <;> simp [suffixes,eval,write,ih,encode,List.append_assoc]

private theorem banks [Fintype Q] [Fintype R] [Fintype A] [DecidableEq R]
    (p : Table Q R A) (q q' : Q) (h : Heads R A) (e : R → Edit A)
    (act : p q h=.move q' e) (st : R → List A) (rs : List R) (skip : Bool) :
    eval (write p) (.active q h skip) (suffixes readHead (fun _ => none)
      (rs.flatMap (fun r => block (Q:=Q) r (st r)))) =
    encode (rs.flatMap (fun r => block (Q:=Q) r ((e r).apply (st r)))) := by
  induction rs generalizing skip with
  | nil => rfl
  | cons r rs ih =>
    let t := rs.flatMap (fun s => block (Q:=Q) s (st s))
    have no : eval (write p) (.active q h true) (suffixes readHead (fun _ => none) t) =
        eval (write p) (.active q h false) (suffixes readHead (fun _ => none) t) :=
      (ih true).trans (ih false).symm
    change eval (write p) (.active q h skip) (suffixes readHead (fun _ => none)
      (Cell.bank r :: ((st r).map (Cell.data r) ++ t))) = _
    simp only [suffixes, eval, write, act]
    rw [cells p q h r (st r) t (e r).pop no]
    simp only [t, ih false]
    simp [Edit.apply, block, encode, List.flatMap_cons, List.flatMap_append, List.append_assoc]

private theorem dump_cells [Fintype Q] [Fintype R] [Fintype A] [DecidableEq R]
    (p : Table Q R A) (q : Q) (h : Heads R A) (k r : R) (render : A→Word)
    (act : p q h=.dump k render) (read : Bool) (xs : List A) (tail : List (Cell Q R A)) :
    eval (write p) (.dump q h read) (suffixes readHead (fun _ => none) (xs.map (.data r)++tail)) =
    (if read then xs.flatMap render else []) ++
      eval (write p) (.dump q h read) (suffixes readHead (fun _ => none) tail) := by
  induction xs with
  | nil => cases read <;> simp
  | cons a xs ih => cases read <;> simp [suffixes,eval,write,act,ih,List.append_assoc]

private theorem dump_banks [Fintype Q] [Fintype R] [Fintype A] [DecidableEq R]
    (p : Table Q R A) (q : Q) (h : Heads R A) (k : R) (render : A→Word)
    (act : p q h=.dump k render) (st : R→List A) (rs : List R) :
    eval (write p) (.dump q h false)
      (suffixes readHead (fun _ => none) (rs.flatMap fun r => block r (st r))) =
      if k∈rs then (st k).flatMap render else [] := by
  have skip (rs : List R) : eval (write p) (.dump q h true)
      (suffixes readHead (fun _ => none) (rs.flatMap fun r => block r (st r)))=[] := by
    cases rs with
    | nil => rfl
    | cons r rs => simp [List.flatMap_cons,block,suffixes,eval,write,silent]
  induction rs with
  | nil => simp [suffixes,eval]
  | cons r rs ih =>
    by_cases same : r=k
    · subst r
      simp [List.flatMap_cons, block, suffixes, eval, write, act,
        dump_cells p q h k k render act, List.append_assoc]
      exact skip rs
    · simp [List.flatMap_cons, block, suffixes, eval, write, act, same, Ne.symm same,
        dump_cells p q h k r render act, List.append_assoc]
      exact ih

/-- Every stack instruction is a physical binary writer, uniformly across
arbitrarily long operands. The reverse scan recovers all register heads,
including the empty stacks, before the output is written. -/
theorem step_writer [Fintype Q] [Fintype R] [Fintype A] (rs : List R)
    (covers : ∀r,r∈rs) (p : Table Q R A) :
    PolynomialWriter (code (Q:=Q) (A:=A) rs)
      (fun c => BoundedLoop.packet (code rs) (next p c)) := by
  classical
  obtain ⟨M,C,d,hm⟩ := bidirectional_writer (readHead (Q:=Q) (R:=R) (A:=A))
    (fun _ => none) (write p) .init
  refine ⟨M,C,d,fun c => ?_⟩
  have top : (rs.flatMap (fun r => block (Q:=Q) r (c.stack r))).foldr readHead (fun _ => none)
      = fun r => (c.stack r).head? := by
    funext r
    rw [heads,if_pos (covers r)]
    cases (c.stack r).head? <;> rfl
  have same : eval (write p) .init (suffixes readHead (fun _ => none) (raw rs c)) =
      BoundedLoop.packet (code rs) (next p c) := by
    simp only [raw,suffixes,eval,write,top,next]
    cases act : p c.pc (fun r => (c.stack r).head?) with
    | stop w => simp [act,silent,BoundedLoop.packet]
    | dump r render => simp [act,dump_banks p _ _ r render act,covers r,BoundedLoop.packet]
    | move q e =>
      simp [act,banks _ _ _ _ _ act,BoundedLoop.packet,code,raw,encode,List.append_assoc]
  simpa only [same,code] using hm (raw rs c)

theorem clocked [Fintype Q] [Fintype R] [Fintype A] (rs : List R)
    (covers : ∀r,r∈rs) (p : Table Q R A) (start : X → Config Q R A) (out : X → Word)
    (T a S b : ℕ) (runs : ∀x, ∃ n≤T*((code rs (start x)).length+1)^a,
        BoundedLoop.Path (code rs) (next p) (S*((code rs (start x)).length+1)^b)
          (start x) n (out x)) : PolynomialWriter (fun x => code rs (start x)) out :=
  BoundedLoop.polynomialWriter_of_path _ _ _ _ _ _ _ _ (step_writer rs covers p) runs

end IsohedralPolycube.StackClock
