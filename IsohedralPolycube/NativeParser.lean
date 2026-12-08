module

public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.StackTrace
public import IsohedralPolycube.BinaryCompiler
public import IsohedralPolycube.TapeFraming

@[expose] public section
noncomputable section
namespace IsohedralPolycube.NativeParser
open Search NativeSyntax StackClock SymbolSweep

inductive Field | tag | variable | binder | literal deriving DecidableEq

instance : Fintype Field :=
  ⟨{.tag, .variable, .binder, .literal}, by intro f; cases f <;> simp⟩

inductive Job | form | term | field (kind : Field) | sign | emit (t : Token) deriving Fintype, DecidableEq
inductive Bank | input | work | ticks | output deriving DecidableEq

instance : Fintype Bank :=
  ⟨{.input, .work, .ticks, .output}, by intro r; cases r <;> simp⟩

inductive Cell | raw (b : Bool) | job (j : Job) | tick | output (t : Option Token) deriving Fintype, DecidableEq
inductive State | run | second (high : Bool) | width (field : Field) | payload (field : Field) (n p : Fin 598)
  deriving Fintype, DecidableEq

private def sat (n : ℕ) : Fin 598 := ⟨min n 597,by omega⟩
private def idx (v : Fin 598) : Option (Fin 597) := index v.val
private theorem idx_sat (n : ℕ) : idx (sat n)=index n := by
  by_cases h : n<597
  · simp [idx,index,sat,Nat.min_eq_left (Nat.le_of_lt h),h]
  · have lo : 597≤n := by omega
    simp [idx,index,sat,Nat.min_eq_right lo,h]

private def reverseGlyph : Cell → Word
  | .output t => (glyph t).reverse
  | _ => []

private def emit (f : Field) (b : Bool) : List (Option Token) := if f=.literal then [some (.bit b)] else []
private def copied (f : Field) (s : Word) : List (Option Token) := (s.flatMap (emit f)).reverse

private theorem copied_other {f : Field} (h : f ≠ .literal) (s : Word) : copied f s = [] := by
  unfold copied
  have empty : s.flatMap (emit f) = [] := List.flatMap_eq_nil_iff.mpr
    (fun b _ => by simp [emit, h])
  rw [empty]
  rfl

private theorem copied_literal (s : Word) :
    copied .literal s = (s.map (fun b => some (.bit b))).reverse := by
  unfold copied
  congr 1
  induction s with
  | nil => rfl
  | cons b s ih => simp [List.flatMap_cons, emit, ih]

private def step (pc : State) (read pop : Bool) (push : List Job) (drop tick : Bool)
    (tokens : List (Option Token)) : Action State Bank Cell :=
  .move pc (fun r => match r with
    | .input => ⟨read,[]⟩
    | .work => ⟨pop,push.map .job⟩
    | .ticks => ⟨drop,if tick then [.tick] else []⟩
    | .output => ⟨false,tokens.map .output⟩)

private def tag (n : ℕ) : List Job × List (Option Token) :=
  match n with
  | 1 => ([.term,.emit .between,.term,.emit .endAtom],[some (.atom true)])
  | 2 => ([.term,.emit .between,.term,.emit .endAtom],[some (.atom false)])
  | 3 => ([.form],[some .neg])
  | 4 => ([.form,.form],[some .conj])
  | 5 => ([.form,.form],[some .disj])
  | 6 => ([.field .binder,.form,.emit .endEx],[])
  | _ => ([],[some .bot])

private def finish (f : Field) (n : Fin 598) : List Job × List (Option Token) :=
  match f with
  | .tag => tag n.val
  | .variable => ([],[some (.var (idx n))])
  | .binder => ([],[some (.ex (idx n))])
  | .literal => ([],[])

@[no_expose] def table : Table State Bank Cell := fun q h => match q with
  | .run => match h .work with
    | none => .dump .output reverseGlyph
    | some (.job .form) => step (.width .tag) false true [] false false []
    | some (.job (.field f)) => step (.width f) false true [] false false []
    | some (.job (.emit t)) => step .run false true [] false false [some t]
    | some (.job .term) => match h .input with
      | some (.raw b) => step (.second b) true true [] false false []
      | _ => .stop []
    | some (.job .sign) => match h .input with
      | some (.raw b) => step .run true true [] false false [some (.bit b)]
      | _ => .stop []
    | _ => .stop []
  | .second a => match h .input with
    | some (.raw b) => match a,b with
      | false,false => step (.width .variable) true false [] false false []
      | false,true => step .run true false [.sign,.field .literal,.field .literal] false false [some .rat]
      | true,false => step .run true false [.term,.term] false false [some .add]
      | true,true => step .run true false [.term,.term] false false [some .mul]
    | _ => .stop []
  | .width f => match h .input with
    | some (.raw true) => step (.width f) true false [] false true (emit f true)
    | some (.raw false) => step (.payload f (sat 0) (sat 1)) true false [] false false (emit f false)
    | _ => .stop []
  | .payload f n p => match h .ticks with
    | none => step .run false false (finish f n).1 false false (finish f n).2
    | some _ => match h .input with
      | some (.raw b) => step (.payload f (sat (n.val+(if b then p.val else 0))) (sat (2*p.val)))
          true false [] true false (emit f b)
      | _ => .stop []

private def banks : List Bank := [.input,.work,.ticks,.output]
private def cfg (pc : State) (input : Word) (work : List Job) (width : ℕ) (out : List (Option Token)) :
    Config State Bank Cell := ⟨pc,fun r => match r with
  | .input => input.map .raw
  | .work => work.map .job
  | .ticks => List.replicate width .tick
  | .output => out.map .output⟩

private theorem instruction (q pc : State) (src : Word) (jobs : List Job) (n : ℕ)
    (out : List (Option Token)) (r p : Bool) (push : List Job) (d u : Bool) (add : List (Option Token))
    (h : table q (fun k => ((cfg q src jobs n out).stack k).head?)=step pc r p push d u add) :
    next table (cfg q src jobs n out)=.inl (cfg pc (if r then src.tail else src)
      (push++(if p then jobs.tail else jobs)) ((if d then n-1 else n)+(if u then 1 else 0)) (add++out)) := by
  unfold next
  simp only [show (cfg q src jobs n out).pc = q from rfl, h]
  dsimp only [step]
  congr 2; funext k
  cases k with
  | input => cases r <;> simp [cfg,Edit.apply,List.map_tail]
  | work => cases p <;> simp [cfg,Edit.apply,List.map_append,List.map_tail]
  | ticks => cases d <;> cases u <;> cases n <;> simp [cfg,Edit.apply,List.replicate_succ]
  | output => simp [cfg,Edit.apply,List.map_append]

private abbrev Run := Moves table

private theorem fieldStart (f : Field) (src jobs n out) :
    Run 1 (cfg .run src (.field f::jobs) n out) (cfg (.width f) src jobs n out) := by
  apply Moves.one; simpa using instruction .run (.width f) src (.field f::jobs) n out false true []
    false false [] (by rfl)

private theorem pushToken (t : Token) (src jobs n out) :
    Run 1 (cfg .run src (.emit t::jobs) n out) (cfg .run src jobs n (some t::out)) := by
  apply Moves.one; simpa using instruction .run .run src (.emit t::jobs) n out false true []
    false false [some t] (by rfl)

private theorem tick_run (f : Field) (m n : ℕ) (src jobs out) :
    Run m (cfg (.width f) (List.replicate m true++src) jobs n out)
      (cfg (.width f) src jobs (n+m) (copied f (List.replicate m true)++out)) := by
  induction m generalizing n out with
  | zero => simpa [copied] using (Moves.refl (p:=table) (cfg (.width f) src jobs n out))
  | succ m ih =>
    let tail := List.replicate m true++src
    have first := instruction (.width f) (.width f) (true::tail) jobs n out true false [] false true
      (emit f true) (by rfl)
    have rest := ih (n+1) (emit f true++out)
    have result := Moves.step (by simpa using first) rest
    cases f <;> simpa [tail,copied,List.replicate_succ,List.reverse_append,List.flatMap_cons,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,emit] using result

private theorem payload_run (f : Field) (ds src : Word) (jobs : List Job) (out : List (Option Token)) (a p : ℕ) :
    ∃ z,Run ds.length (cfg (.payload f (sat a) (sat p)) (ds++src) jobs ds.length out)
      (cfg (.payload f (sat (a+p*magnitude ds)) z) src jobs 0 (copied f ds++out)) := by
  induction ds generalizing a p out with
  | nil => exact ⟨sat p,by simp [magnitude,copied]; exact Moves.refl _⟩
  | cons b ds ih =>
    let a' := a+(if b then p else 0)
    have aeq : sat ((sat a).val+(if b then (sat p).val else 0))=sat a' := by
      apply Fin.ext; dsimp [sat,a']; cases b <;> simp <;> omega
    have peq : sat (2*(sat p).val)=sat (2*p) := by apply Fin.ext; dsimp [sat]; omega
    have first := instruction (.payload f (sat a) (sat p)) (.payload f (sat a') (sat (2*p)))
      (b::(ds++src)) jobs (ds.length+1) out true false [] true false (emit f b) (by
        simp [table,cfg,List.replicate_succ,aeq,peq])
    obtain ⟨z,tail⟩ := ih (emit f b++out) a' (2*p)
    have val : a'+2*p*magnitude ds=a+p*magnitude (b::ds) := by cases b <;> simp [a',magnitude] <;> ring
    refine ⟨z,?_⟩
    simpa only [List.length_cons,List.cons_append,copied,List.flatMap_cons,List.reverse_append,val,
      List.append_assoc,show (emit f b).reverse=emit f b by cases f <;> rfl] using
        Moves.step (by simpa using first) tail

private theorem number (f : Field) (n : ℕ) (src : Word) (jobs : List Job) (out : List (Option Token)) :
    Run ((natCode n).length+1) (cfg (.width f) (natCode n++src) jobs 0 out)
      (cfg .run src ((finish f (sat n)).1++jobs)
        0 ((finish f (sat n)).2++copied f (natCode n)++out)) := by
  let d := bits n
  let w := List.replicate d.length true
  let h := copied f w++out
  let h' := emit f false++h
  have scan := tick_run f d.length 0 (false::(d++src)) jobs out
  have zero := instruction (.width f) (.payload f (sat 0) (sat 1)) (false::(d++src)) jobs d.length h
    true false [] false false (emit f false) (by rfl)
  obtain ⟨z,rest⟩ := payload_run f d src jobs h' 0 1
  have tail := instruction (.payload f (sat n) z) .run src jobs 0 (copied f d++h')
    false false (finish f (sat n)).1 false false (finish f (sat n)).2 (by rfl)
  have res : Run (((d.length+1)+d.length)+1) (cfg (.width f) ((w++false::d)++src) jobs 0 out)
      (cfg .run src ((finish f (sat n)).1++jobs) 0 ((finish f (sat n)).2++copied f d++h')) := by
    apply Moves.append (Moves.append (Moves.append (by simpa [w,h,List.append_assoc] using scan)
      (Moves.one (by simpa [h'] using zero))) (by simpa [d,magnitude_bits] using rest))
    exact Moves.one (by simpa [List.append_assoc] using tail)
  have rev : (emit f false).reverse=emit f false := by cases f <;> rfl
  simpa [natCode, d, w, h, h', copied, List.flatMap_append, List.reverse_append,
    List.append_assoc, rev, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using res


private def stored (t : List Token) : List (Option Token) := (t.map some).reverse

private theorem stored_append (s t : List Token) : stored (s++t)=stored t++stored s := by
  simp [stored,List.reverse_append]

/-- Consume a prefix and replace a prefix of pending instructions. The four
arbitrary suffixes in sequencing are untouched until the first trace ends. -/
private def Rewrites (clock : ℕ) (w : Word) (jobs later : List Job) (tokens : List Token) : Prop :=
  ∀ (s : Word) (j : List Job) (o : List (Option Token)),∃ k≤clock,
    Run k (cfg .run (w++s) (jobs++j) 0 o) (cfg .run s (later++j) 0 (stored tokens++o))

private abbrev Reads (clock : ℕ) (w : Word) (jobs : List Job) (tokens : List Token) :=
  Rewrites clock w jobs [] tokens

private theorem follow {n m w v jobs later a b}
    (h : Rewrites n w jobs later a) (g : Reads m v later b) : Reads (n+m) (w++v) jobs (a++b) := by
  intro s j o
  obtain ⟨k,hk,first⟩ := h (v++s) j o
  obtain ⟨l,hl,rest⟩ := g s j (stored a++o)
  exact ⟨k+l,Nat.add_le_add hk hl,by simpa [stored_append,List.append_assoc] using first.append rest⟩

private theorem sequence {n m w v jobs next a b}
    (h : Reads n w jobs a) (g : Reads m v next b) : Reads (n+m) (w++v) (jobs++next) (a++b) := by
  intro s j o
  obtain ⟨k,hk,first⟩ := h (v++s) (next++j) o
  obtain ⟨l,hl,rest⟩ := g s j (stored a++o)
  exact ⟨k+l,Nat.add_le_add hk hl,by simpa [stored_append,List.append_assoc] using first.append rest⟩

private theorem relax {n m w jobs a} (h : Reads n w jobs a) (bound : n ≤ m) : Reads m w jobs a := by
  intro s j o; obtain ⟨k,hk,tr⟩ := h s j o; exact ⟨k,hk.trans bound,tr⟩

private theorem empty : Reads 0 [] [] [] := by
  intro s j o
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [stored] using (Moves.refl (p := table) (cfg .run s j 0 o))

private theorem token (t : Token) : Reads 1 [] [.emit t] [t] := by
  intro s j o
  exact ⟨1,by omega,by simpa [stored] using pushToken t s j 0 o⟩

private theorem header (n : ℕ) (hn : n≤6) :
    Rewrites ((natCode n).length+2) (natCode n) [.form] (tag n).1 ((tag n).2.filterMap id) := by
  intro s j o
  have start := instruction .run (.width .tag) (natCode n++s) (.form::j) 0 o false true [] false false [] (by rfl)
  have endRun := number .tag n s j o
  have inside : (sat n).val=n := Nat.min_eq_left (by omega)
  have tg : stored ((tag n).2.filterMap id)=(tag n).2 := by interval_cases n <;> rfl
  refine ⟨1+((natCode n).length+1),by omega,?_⟩
  rw [tg]
  simpa [finish, inside, copied_other (by decide : Field.tag ≠ .literal)] using
    (Moves.one (by simpa using start)).append endRun

private def termHeader (a b : Bool) : State × List Job × List (Option Token) :=
  match a,b with
  | false,false => (.width .variable,[],[])
  | false,true => (.run,[.sign,.field .literal,.field .literal],[some .rat])
  | true,false => (.run,[.term,.term],[some .add])
  | true,true => (.run,[.term,.term],[some .mul])

private theorem term_head (a b : Bool) (s j o) :
    Run 2 (cfg .run (a::b::s) (.term::j) 0 o)
      (cfg (termHeader a b).1 s ((termHeader a b).2.1++j) 0 ((termHeader a b).2.2++o)) := by
  have first := instruction .run (.second a) (a::b::s) (.term::j) 0 o true true [] false false [] (by rfl)
  have second := instruction (.second a) (termHeader a b).1 (b::s) j 0 o true false
      (termHeader a b).2.1 false false (termHeader a b).2.2 (by cases a <;> cases b <;> rfl)
  exact (Moves.one (by simpa using first)).append (Moves.one (by simpa using second))

private theorem term_rewrite (a b : Bool) (q) (hq : (termHeader a b).1=.run) (h : stored q=(termHeader a b).2.2) :
    Rewrites 2 [a,b] [.term] (termHeader a b).2.1 q := by
  intro s j o; exact ⟨2,by omega,by simpa [hq,h] using term_head a b s j o⟩

private theorem readVariable (i : ℕ) : Reads (2+((natCode i).length+1)) ([false,false]++natCode i)
    [.term] [.var (index i)] := by
  intro s j o
  have h := term_head false false (natCode i++s) j o
  have tail := number .variable i s j o
  exact ⟨_, le_rfl, by
    simpa [termHeader, finish, idx_sat, stored, copied_other (by decide : Field.variable ≠ .literal)]
      using h.append tail⟩

private theorem literal (n : ℕ) : Reads (1+((natCode n).length+1)) (natCode n) [.field .literal]
    ((natCode n).map .bit) := by
  intro s j o
  have h := fieldStart .literal (natCode n++s) j 0 o
  have tail := number .literal n s j o
  exact ⟨_, le_rfl, by
    simpa [stored, copied_literal, finish, List.map_map, Function.comp_def] using h.append tail⟩

private theorem binder (i : ℕ) : Reads (1+((natCode i).length+1)) (natCode i) [.field .binder]
    [.ex (index i)] := by
  intro s j o
  have h := fieldStart .binder (natCode i++s) j 0 o
  have tail := number .binder i s j o
  exact ⟨_, le_rfl, by
    simpa [stored, finish, idx_sat, copied_other (by decide : Field.binder ≠ .literal)]
      using h.append tail⟩

private theorem sign (b : Bool) : Reads 1 [b] [.sign] [.bit b] := by
  intro s j o
  have h := instruction .run .run (b::s) (.sign::j) 0 o true true [] false false [some (.bit b)] (by rfl)
  exact ⟨1,by omega,Moves.one (by simpa [stored] using h)⟩

private theorem term_run (t : Term) :
    Reads (12*(termCode t).length) (termCode t) [.term] (NativeSyntax.term t) := by
  induction t with
  | var i =>
    apply relax (readVariable i)
    simp [termCode]; omega
  | const q =>
    have h := follow (term_rewrite false true [.rat] rfl rfl)
      (sequence (sign (decide (q.num<0))) (sequence (literal q.num.natAbs) (literal q.den)))
    apply relax (by simpa [termCode, NativeSyntax.term, intCode, List.map_append, List.append_assoc] using h)
    simp [termCode,intCode]; omega
  | add a b ia ib =>
    have h := follow (term_rewrite true false [.add] rfl rfl) (sequence ia ib)
    apply relax (by simpa [termCode,NativeSyntax.term,List.append_assoc] using h)
    simp [termCode]; omega
  | mul a b ia ib =>
    have h := follow (term_rewrite true true [.mul] rfl rfl) (sequence ia ib)
    apply relax (by simpa [termCode,NativeSyntax.term,List.append_assoc] using h)
    simp [termCode]; omega

private theorem nat_length (i : ℕ) : 0<(natCode i).length := by simp [natCode]

private theorem form_run (f : Formula) :
    Reads (30*(formulaCode f).length) (formulaCode f) [.form] (form f) := by
  induction f with
  | bot =>
    have h := follow (header 0 (by decide)) empty
    apply relax (by simpa [formulaCode,form,tag] using h)
    have := nat_length 0; simp [formulaCode]; omega
  | eq a b | le a b =>
    have tail := sequence (term_run a) (sequence (token .between) (sequence (term_run b) (token .endAtom)))
    first
    | have h := follow (header 1 (by decide)) tail
      apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
      have := nat_length 1; simp [formulaCode]; omega
    | have h := follow (header 2 (by decide)) tail
      apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
      have := nat_length 2; simp [formulaCode]; omega
  | neg f ih =>
    have h := follow (header 3 (by decide)) ih
    apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
    have := nat_length 3; simp [formulaCode]; omega
  | conj f g ih jh | disj f g ih jh =>
    have tail := sequence ih jh
    first
    | have h := follow (header 4 (by decide)) tail
      apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
      have := nat_length 4; simp [formulaCode]; omega
    | have h := follow (header 5 (by decide)) tail
      apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
      have := nat_length 5; simp [formulaCode]; omega
  | ex i f ih =>
    have h := follow (header 6 (by decide)) (sequence (binder i) (sequence ih (token .endEx)))
    apply relax (by simpa [formulaCode,form,tag,List.append_assoc] using h)
    have := nat_length 6
    simp [formulaCode]; omega

private def start (f : Formula) := cfg .run (formulaCode f) [.form] 0 [some .zero,some .pad,none]

private abbrev Letter := StackClock.Cell State Bank Cell

private def rawData (b : Bool) : Letter := .data .input (.raw b)

private theorem startup : PolynomialWriter formulaCode (fun f => code banks (start f)) := by
  let K := max (glyph (rawData false)).length (glyph (rawData true)).length
  let g : FiniteSweep.Program Unit K := fun _ b =>
    ((), ⟨glyph (rawData b), by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _⟩)
  have G (s : Word) : FiniteSweep.eval g () s=encode (s.map rawData) := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [g,FiniteSweep.eval,encode] using congrArg (glyph (rawData b)++·) ih
  have machine : PolynomialWriter (id : Word → Word) (fun s => encode (s.map rawData)) := by
    obtain ⟨m, C, d, run⟩ := FiniteSweep.writer g ()
    exact ⟨m, C, d, fun s => by simpa only [G] using run s⟩
  let left : List Letter := [.pc .run,.bank .input]
  let right : List Letter := [.bank .work,.data .work (.job .form),.bank .ticks,.bank .output,
    .data .output (.output (some .zero)),.data .output (.output (some .pad)),.data .output (.output none)]
  have fixed := (TapeFraming.frame_writer (encode left) (encode right)).pull
    (fun f => encode ((formulaCode f).map rawData))
  have rawStart (f : Formula) :
      raw banks (start f) = left ++ (formulaCode f).map rawData ++ right := by
    simp [banks, start, cfg, raw, block, left, right, rawData, List.flatMap_cons,
      List.map_map, Function.comp_def]
  have encoded (f : Formula) :
      code banks (start f) = encode left ++ encode ((formulaCode f).map rawData) ++ encode right := by
    rw [code, rawStart]
    simp only [encode, List.flatMap_append]
  obtain ⟨m, C, d, run⟩ := (machine.pull formulaCode).comp fixed
  exact ⟨m, C, d, fun f => by simpa only [encoded, id_eq] using run f⟩

private theorem reverse_flatMap {A B} (l : List A) (g : A→List B) :
    l.reverse.flatMap (fun a => (g a).reverse)=(l.flatMap g).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_append,List.reverse_append,ih]

private theorem halt (x : List (Option Token)) :
    next table (cfg .run [] [] 0 x.reverse)=.inr (encode x).reverse := by
  change Sum.inr (α := Config State Bank Cell) ((x.reverse.map Cell.output).flatMap reverseGlyph) = _
  rw [List.flatMap_map]
  exact congrArg Sum.inr (reverse_flatMap x (glyph (A := Option Token)))

/-- Decode the public self-delimiting tape into framed native tokens.
All numerical indices and rationals are read from their bit fields. -/
theorem source_writer : PolynomialWriter formulaCode (fun f => encode (BlockLoops.frame (source f))) := by
  classical
  let output := fun f => encode (BlockLoops.frame (source f))
  have parse : PolynomialWriter (fun f => code banks (start f)) (fun f => (output f).reverse) := by
    apply compile_poly banks (by intro r; cases r <;> simp [banks]) table 30 1 start
    intro f
    obtain ⟨k,hk,tr⟩ := form_run f [] [] [some .zero,some .pad,none]
    refine ⟨k,cfg .run [] [] 0 (BlockLoops.frame (source f)).reverse,?_,?_,halt (BlockLoops.frame (source f))⟩
    · simp [banks,raw,start,cfg,block] at *
      omega
    · simpa [start,source,BlockLoops.frame,stored,List.reverse_cons,List.append_assoc] using tr
  have rev := SweepMachine.reverse_writer.pull (fun f => (output f).reverse)
  simpa [output] using (startup.comp parse).comp rev

private def strip : Program (Fin 4) (Option Token) := fun i t =>
  if h : i.val<3 then (⟨i.val+1,by omega⟩,[]) else (i,t.elim [] glyph)

private theorem strip_body (xs : List Token) : eval strip 3 (xs.map some)=encode xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [strip,eval,encode] using congrArg (glyph a++·) ih

/-- The unframed prefix form used by the native projection solver. -/
theorem formula_writer : PolynomialWriter formulaCode (fun f => encode (form f)) := by
  have w := (writer strip 0).pull (fun f => BlockLoops.frame (source f))
  apply source_writer.comp
  simpa [source,BlockLoops.frame,strip,eval,strip_body] using w

end IsohedralPolycube.NativeParser
