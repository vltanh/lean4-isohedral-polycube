module

public import IsohedralPolycube.DuplicateTape
public import IsohedralPolycube.TapeFraming

@[expose] public section

namespace IsohedralPolycube.MarkedCopies

open SymbolSweep

/-- One block for each position of the input, with that occurrence marked.
The boundary is distinct from every letter, even for repeated letters. -/
inductive Mark (A : Type) where
  | boundary
  | data (a : A) (here : Bool)
  deriving Fintype

def block {A} (left : List A) (a : A) (right : List A) : List (Mark A) :=
  .boundary :: left.map (fun x => .data x false) ++ .data a true :: right.map (fun x => .data x false)

def blocksFrom {A} (left : List A) : List A → List (Mark A)
  | [] => []
  | a::right => block left a right ++ blocksFrom (left++[a]) right
termination_by right => right.length

def copies {A} (xs : List A) := blocksFrom [] xs

private inductive Token (A : Type) where
  | start | before (a : A) | after (a : A) | divider | written (x : Mark A)
  deriving Fintype

private structure Cfg (A : Type) where
  left : List A
  right : List A
  acc : List (Mark A)

private def body {A} (x : Cfg A) : List (Token A) :=
  x.left.map .before ++ x.right.map .after ++ .divider :: x.acc.map .written

private def tape {A} (x : Cfg A) := Token.start :: body x

private noncomputable def code {A} [Fintype A] (x : Cfg A) := encode (tape x)

private noncomputable def advance {A} [Fintype A] : Cfg A → Sum (Cfg A) Word
  | ⟨_,[],acc⟩ => .inr (encode acc)
  | ⟨l,a::r,acc⟩ => .inl ⟨l++[a],r,acc++block l a r⟩

private inductive Mode where
  | forward (moved : Bool) | copy (marked : Bool) | collect | ignore
  deriving Fintype

private noncomputable def runMode {A : Type} [Fintype A] : SymbolSweep.Program Mode (Token A)
  | .forward _, .start => (.copy false,glyph (.written (.boundary : Mark A) : Token A))
  | .forward b, .before a => (.forward b,glyph (.before a : Token A))
  | .forward false, .after a => (.forward true,glyph (.before a : Token A))
  | .forward true, .after a => (.forward true,glyph (.after a : Token A))
  | .forward b, .divider => (.forward b,glyph (.divider : Token A))
  | .forward b, .written z => (.forward b,glyph (.written z : Token A))
  | .copy b, .before a => (.copy b,glyph (.written (.data a false) : Token A))
  | .copy b, .after a => (.copy true,glyph (.written (.data a (!b)) : Token A))
  | .copy _, _ => (.ignore,[])
  | .collect, .start => (.ignore,[])
  | .collect, .written z => (.collect,glyph z)
  | .collect, _ => (.collect,[])
  | .ignore, _ => (.ignore,[])

private def has {A} : Token A → Bool → Bool
  | .after _,_ => true
  | _,b => b

private noncomputable def machine {A : Type} [Fintype A] :
    SymbolSweep.Program (Option Mode) (Token A × Bool)
  | none,(_,true) => (some (.forward false),[false]++glyph (.start : Token A))
  | none,(_,false) => (some .collect,[true])
  | some q,(t,_) => let r := runMode q t; (some r.1,r.2)

private theorem run_rest {A : Type} [Fintype A] (q : Mode) (xs : List (Token A)) :
    SymbolSweep.eval machine (some q) (suffixes has false xs) = SymbolSweep.eval runMode q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [suffixes,SymbolSweep.eval,machine,ih]

private theorem has_body {A} (x : Cfg A) (b : Bool) :
    (body x).foldr has b = (!x.right.isEmpty || b) := by
  have scan {B} (f : B → Token A) (skip : ∀ z v, has (f z) v = v) (xs : List B) (v : Bool) :
      (xs.map f).foldr has v = v := by
    induction xs with
    | nil => rfl
    | cons z xs ih => simp [skip,ih]
  simp only [body,List.foldr_append,List.foldr_cons,has,
    scan (fun z => Token.written z) (fun _ _ => rfl),
    scan (fun a => Token.before a) (fun _ _ => rfl)]
  cases x.right <;> rfl

private theorem map_pass {A B : Type} [Fintype A] (q : Mode) (f : B → Token A)
    (dst : B → Word) (pass : ∀ z, runMode q (f z) = (q,dst z))
    (xs : List B) (suffix : List (Token A)) :
    SymbolSweep.eval runMode q (xs.map f ++ suffix) =
      xs.flatMap dst ++ SymbolSweep.eval runMode q suffix := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [SymbolSweep.eval,pass,ih,List.flatMap_cons,List.append_assoc]

private theorem ignore_all {A : Type} [Fintype A] (xs : List (Token A)) :
    SymbolSweep.eval runMode .ignore xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [SymbolSweep.eval,runMode,ih]

private theorem instruction {A : Type} [Fintype A] (x : Cfg A) :
    SymbolSweep.eval machine none (suffixes has false (tape x ++ tape x)) =
      BoundedLoop.packet code (advance x) := by
  rcases x with ⟨l,r,acc⟩
  cases r with
  | nil =>
    let rest := body (⟨l,[],acc⟩ : Cfg A)
    have h : (rest++Token.start::rest).foldr has false = false := by
      simp [rest,List.foldr_append,has_body,has]
    simp only [tape,List.cons_append,suffixes,SymbolSweep.eval,h,machine,run_rest,advance,
      BoundedLoop.packet,List.singleton_append,List.cons.injEq,true_and]
    change SymbolSweep.eval runMode .collect (l.map Token.before ++ Token.divider ::
      (acc.map Token.written ++ tape ⟨l,[],acc⟩)) = encode acc
    rw [map_pass .collect Token.before (fun _ => []) (fun _ => rfl)]
    simp only [List.flatMap_nil_right,List.nil_append,SymbolSweep.eval,runMode,List.nil_append]
    rw [map_pass .collect Token.written glyph (fun _ => rfl)]
    simp [tape,SymbolSweep.eval,runMode,ignore_all,encode]
  | cons a r =>
    let x : Cfg A := ⟨l,a::r,acc⟩
    let next : Cfg A := ⟨l++[a],r,acc++block l a r⟩
    have h : (body x ++ Token.start::body x).foldr has false = true := by
      simp [List.foldr_append,has_body,x]
    change SymbolSweep.eval machine none (suffixes has false (Token.start ::
      (body x ++ Token.start::body x))) = false::encode (tape next)
    simp only [suffixes,SymbolSweep.eval,h,machine,run_rest,List.singleton_append,List.cons_append,
      List.cons.injEq,true_and]
    have scanC : SymbolSweep.eval runMode (.copy false) (body x) =
        encode ((l.map (fun z => Mark.data z false) ++ .data a true :: r.map (fun z => .data z false)).map Token.written) := by
      simp only [x,body,List.map_cons,List.append_assoc]
      rw [map_pass (.copy false) Token.before (fun z => glyph (.written (.data z false) : Token A))
        (fun _ => rfl)]
      simp only [SymbolSweep.eval,runMode,Bool.not_false]
      rw [map_pass (.copy true) Token.after (fun z => glyph (.written (.data z false) : Token A))
        (fun _ => rfl)]
      simp [SymbolSweep.eval,runMode,ignore_all,encode,List.flatMap_append,List.flatMap_map,
        Function.comp_def,List.append_assoc]
    change glyph (.start : Token A) ++ SymbolSweep.eval runMode (.forward false)
        (body x ++ .start :: body x) = encode (tape next)
    simp only [x,body,List.map_cons,List.append_assoc]
    rw [map_pass (.forward false) Token.before (fun z => glyph (.before z : Token A)) (fun _ => rfl)]
    simp only [SymbolSweep.eval,runMode]
    rw [map_pass (.forward true) Token.after (fun z => glyph (.after z : Token A)) (fun _ => rfl)]
    simp only [SymbolSweep.eval,runMode]
    rw [map_pass (.forward true) Token.written (fun z => glyph (.written z : Token A)) (fun _ => rfl)]
    simp only [SymbolSweep.eval,runMode]
    rw [scanC]
    simp [next,tape,body,block,encode,List.flatMap_append,List.flatMap_map,Function.comp_def,
      List.append_assoc]

private theorem step_writer {A : Type} [Fintype A] :
    PolynomialWriter (code (A := A)) (fun x => BoundedLoop.packet code (advance x)) := by
  have doubled : PolynomialWriter (code (A := A)) (fun x => encode (tape x ++ tape x)) := by
    obtain ⟨m,C,d,h⟩ := DuplicateTape.duplicate_writer
    exact ⟨m,C,d,fun x => by simpa [code,encode,List.flatMap_append] using h (code x)⟩
  apply doubled.comp
  obtain ⟨m,C,d,h⟩ := bidirectional_writer (has (A := A)) false machine none
  exact ⟨m,C,d,fun x => by simpa only [instruction] using h (tape x ++ tape x)⟩

private theorem glyph_budget {A : Type} [Fintype A] (xs : List A) :
    xs.length ≤ (encode xs).length ∧ (encode xs).length ≤ Fintype.card A*xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    have ha := ((Fintype.equivFin A) a).isLt
    change _ ≤ (glyph a ++ encode xs).length ∧ (glyph a ++ encode xs).length ≤ _
    simp only [glyph,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.mul_succ]
    omega

private theorem cfg_room {A : Type} [Fintype A] (l r : List A) (acc : List (Mark A))
    (N : ℕ) (len : l.length+r.length=N) (prefix : acc.length ≤ l.length*(N+1)) :
  (code (⟨l,r,acc⟩ : Cfg A)).length ≤ Fintype.card (Token A)*(N+2)^2 := by
  apply (glyph_budget _).2.trans
  apply Nat.mul_le_mul_left
  simp only [tape,body,List.length_cons,List.length_append,List.length_map]
  have hp := Nat.mul_le_mul_right (N+1) (show l.length≤N by omega)
  nlinarith

private theorem trace {A : Type} [Fintype A] (l r : List A) (acc : List (Mark A))
    (N : ℕ) (len : l.length+r.length=N) (prefix : acc.length ≤ l.length*(N+1)) :
    BoundedLoop.Path code advance (Fintype.card (Token A)*(N+2)^2)
      ⟨l,r,acc⟩ (r.length+1) (encode (acc++blocksFrom l r)) := by
  induction r generalizing l acc with
  | nil =>
    simpa [blocksFrom] using (BoundedLoop.Path.done (next := advance) (cfg_room _ _ _ _ len prefix) rfl)
  | cons a r ih =>
    apply BoundedLoop.Path.more (cfg_room _ _ _ _ len prefix) rfl
    have len' : (l++[a]).length+r.length=N := by simp at len ⊢; omega
    have pre' : (acc++block l a r).length ≤ (l++[a]).length*(N+1) := by
      simp [block,List.append_assoc] at len ⊢
      nlinarith
    simpa only [blocksFrom,List.append_assoc] using ih (l++[a]) (acc++block l a r) len' pre'

private theorem initial_writer {A : Type} [Fintype A] :
    PolynomialWriter (encode : List A → Word) (fun xs => code (⟨[],xs,[]⟩ : Cfg A)) := by
  let p : Program Unit A := fun _ a => ((),glyph (.after a : Token A))
  have h (xs : List A) : SymbolSweep.eval p () xs = encode (xs.map (Token.after (A := A))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [SymbolSweep.eval,p,ih,encode,List.flatMap_cons]
  obtain ⟨m,C,d,hm⟩ := SymbolSweep.writer p ()
  have letters : PolynomialWriter (encode : List A → Word) (fun xs => encode (xs.map Token.after)) :=
    ⟨m,C,d,fun w => by simpa only [h] using hm w⟩
  have frame := (TapeFraming.frame_writer (glyph (Token.start : Token A))
    (glyph (Token.divider : Token A))).pull (fun xs : List A => encode (xs.map Token.after))
  simpa [code,tape,body,encode,List.flatMap_append,List.flatMap_cons,List.append_assoc] using letters.comp frame

/-- Starting with one source tape, generate all singly marked copies,
including their boundaries, in deterministic polynomial time. Each
outer iteration is an ordinary binary machine trajectory. -/
theorem marked_writer {A : Type} [Fintype A] :
    PolynomialWriter (encode : List A → Word) (fun xs => encode (copies xs)) := by
  let initial := fun xs : List A => (⟨[],xs,[]⟩ : Cfg A)
  have runner : PolynomialWriter (fun xs => code (initial xs)) (fun xs => encode (copies xs)) := by
    apply BoundedLoop.polynomialWriter_of_path code advance initial _ 1 1 (4*Fintype.card (Token A)) 2 step_writer
    intro xs
    have count := (glyph_budget (tape (initial xs))).1
    change (tape (initial xs)).length ≤ (code (initial xs)).length at count
    have lb : xs.length+2 ≤ (code (initial xs)).length := by
      simpa [tape,body,initial,Nat.add_comm] using count
    have old := trace ([] : List A) xs ([] : List (Mark A)) xs.length (by simp) (by simp)
    have weaken {x n out R S} (hs : R ≤ S) (h : BoundedLoop.Path code advance R x n out) :
        BoundedLoop.Path (code (A := A)) advance S x n out := by
      induction h with
      | done size step => exact .done (size.trans hs) step
      | more size step tail ih => exact .more (size.trans hs) step ih
    refine ⟨xs.length+1,by simp <;> omega,?_⟩
    apply weaken _ (by simpa [copies,initial] using old)
    have per : (xs.length+2)^2 ≤ ((code (initial xs)).length+1)^2 := Nat.pow_le_pow_left (by omega) _
    have h := Nat.mul_le_mul_left (Fintype.card (Token A)) per
    nlinarith
  -- Frame initialization using a fixed source prefix and suffix.
  exact (initial_writer (A := A)).comp runner

end IsohedralPolycube.MarkedCopies
