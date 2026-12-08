module

public import IsohedralPolycube.EncodedSize

@[expose] public section

namespace IsohedralPolycube.PrefixWriter
open Search

/-! Serialize a stored syntax tree. Each natural field is a little-endian digit
list, and a signed field has a separate sign bit. The interpreter inspects one
syntax constructor or one digit cell in each transition. The final reversal
also has a transition for each output bit. -/

inductive StoredTerm where
  | var (digits : Word)
  | const (negative : Bool) (numerator denominator : Word)
  | add (a b : StoredTerm)
  | mul (a b : StoredTerm)

inductive StoredFormula where
  | bot
  | eq (a b : StoredTerm)
  | le (a b : StoredTerm)
  | neg (a : StoredFormula)
  | conj (a b : StoredFormula)
  | disj (a b : StoredFormula)
  | ex (digits : Word) (a : StoredFormula)

/-- Representation of the source tree, before prefix tags and width headers
are emitted. Magnitude fields include no width counters or delimiters. -/
def storeTerm : Term → StoredTerm
  | .var i => .var (bits i)
  | .const r => .const (decide (r.num < 0)) (bits r.num.natAbs) (bits r.den)
  | .add a b => .add (storeTerm a) (storeTerm b)
  | .mul a b => .mul (storeTerm a) (storeTerm b)

def storeFormula : Formula → StoredFormula
  | .bot => .bot
  | .eq a b => .eq (storeTerm a) (storeTerm b)
  | .le a b => .le (storeTerm a) (storeTerm b)
  | .neg a => .neg (storeFormula a)
  | .conj a b => .conj (storeFormula a) (storeFormula b)
  | .disj a b => .disj (storeFormula a) (storeFormula b)
  | .ex i a => .ex (bits i) (storeFormula a)

private def field (ds : Word) : Word := List.replicate ds.length true ++ false :: ds

private def termWord : StoredTerm → Word
  | .var ds => [false,false] ++ field ds
  | .const sign n d => [false,true,sign] ++ field n ++ field d
  | .add a b => [true,false] ++ termWord a ++ termWord b
  | .mul a b => [true,true] ++ termWord a ++ termWord b

private def formulaWord : StoredFormula → Word
  | .bot => field (bits 0)
  | .eq a b => field (bits 1) ++ termWord a ++ termWord b
  | .le a b => field (bits 2) ++ termWord a ++ termWord b
  | .neg a => field (bits 3) ++ formulaWord a
  | .conj a b => field (bits 4) ++ formulaWord a ++ formulaWord b
  | .disj a b => field (bits 5) ++ formulaWord a ++ formulaWord b
  | .ex i a => field (bits 6) ++ field i ++ formulaWord a

private theorem stored_term_word (a : Term) : termWord (storeTerm a) = termCode a := by
  induction a <;> simp [storeTerm, termWord, field, termCode, natCode, intCode, List.append_assoc, *]

private theorem stored_formula_word (f : Formula) : formulaWord (storeFormula f) = formulaCode f := by
  induction f <;> simp [storeFormula, formulaWord, field, formulaCode, natCode,
    stored_term_word, List.append_assoc, *]

inductive Job where
  | emit (b : Bool)
  | number (digits : Word)
  | header (digits : Word)
  | payload (digits : Word)
  | term (a : StoredTerm)
  | formula (a : StoredFormula)

/-- Pop one job, prepend these jobs in order, and optionally emit a single bit.
Only the constants zero through six use `bits` here. -/
def expand : Job → List Job × Option Bool
  | .emit b => ([], some b)
  | .number ds => ([.header ds, .payload ds], none)
  | .header [] => ([], some false)
  | .header (_ :: ds) => ([.header ds], some true)
  | .payload [] => ([], none)
  | .payload (b :: ds) => ([.payload ds], some b)
  | .term (.var ds) => ([.emit false, .emit false, .number ds], none)
  | .term (.const sign n d) => ([.emit false, .emit true, .emit sign, .number n, .number d], none)
  | .term (.add a b) => ([.emit true, .emit false, .term a, .term b], none)
  | .term (.mul a b) => ([.emit true, .emit true, .term a, .term b], none)
  | .formula .bot => ([.number (bits 0)], none)
  | .formula (.eq a b) => ([.number (bits 1), .term a, .term b], none)
  | .formula (.le a b) => ([.number (bits 2), .term a, .term b], none)
  | .formula (.neg a) => ([.number (bits 3), .formula a], none)
  | .formula (.conj a b) => ([.number (bits 4), .formula a, .formula b], none)
  | .formula (.disj a b) => ([.number (bits 5), .formula a, .formula b], none)
  | .formula (.ex ds a) => ([.number (bits 6), .number ds, .formula a], none)

theorem expand_pushes_at_most_five (j : Job) : (expand j).1.length ≤ 5 := by
  cases j with
  | emit b => simp [expand] <;> decide
  | number ds => simp [expand] <;> decide
  | header ds => cases ds <;> simp [expand] <;> decide
  | payload ds => cases ds <;> simp [expand] <;> decide
  | term t => cases t <;> simp [expand] <;> decide
  | formula f => cases f <;> simp [expand] <;> decide

private def numberTicks (ds : Word) := 2 * ds.length + 3

private def termTicks : StoredTerm → ℕ
  | .var ds => 3 + numberTicks ds
  | .const _ n d => 4 + numberTicks n + numberTicks d
  | .add a b | .mul a b => 3 + termTicks a + termTicks b

private def formulaTicks : StoredFormula → ℕ
  | .bot => 1 + numberTicks (bits 0)
  | .eq a b => 1 + numberTicks (bits 1) + termTicks a + termTicks b
  | .le a b => 1 + numberTicks (bits 2) + termTicks a + termTicks b
  | .neg a => 1 + numberTicks (bits 3) + formulaTicks a
  | .conj a b => 1 + numberTicks (bits 4) + formulaTicks a + formulaTicks b
  | .disj a b => 1 + numberTicks (bits 5) + formulaTicks a + formulaTicks b
  | .ex ds a => 1 + numberTicks (bits 6) + numberTicks ds + formulaTicks a

private def weight : Job → ℕ
  | .emit _ => 1
  | .number ds => numberTicks ds
  | .header ds | .payload ds => ds.length + 1
  | .term t => termTicks t
  | .formula f => formulaTicks f

private def word : Job → Word
  | .emit b => [b]
  | .number ds => field ds
  | .header ds => List.replicate ds.length true ++ [false]
  | .payload ds => ds
  | .term t => termWord t
  | .formula f => formulaWord f

private def clock (pending : List Job) := (pending.map weight).sum

private theorem expansion_ticks (j : Job) : clock (expand j).1 + 1 = weight j := by
  cases j with
  | emit b => rfl
  | number ds => simp [expand,clock,weight,numberTicks] <;> omega
  | header ds => cases ds <;> simp [expand,clock,weight] <;> omega
  | payload ds => cases ds <;> simp [expand,clock,weight] <;> omega
  | term t => cases t <;> simp [expand,clock,weight,termTicks] <;> omega
  | formula f => cases f <;> simp [expand,clock,weight,formulaTicks] <;> omega

private theorem expansion_word (j : Job) :
    (expand j).2.toList ++ (expand j).1.flatMap word = word j := by
  cases j with
  | emit b => rfl
  | number ds => simp [expand,word,field,List.append_assoc]
  | header ds => cases ds <;> simp [expand,word,List.replicate_succ]
  | payload ds => cases ds <;> simp [expand,word]
  | term t => cases t <;> simp [expand,word,termWord,List.append_assoc]
  | formula f => cases f <;> simp [expand,word,formulaWord,List.append_assoc]

private theorem decreasing (j : Job) (pending : List Job) :
    clock ((expand j).1 ++ pending) < clock (j::pending) := by
  have h := expansion_ticks j
  simp [clock] at *
  omega

/-- Each transfer moves one output bit from the reversed accumulator onto
the front of the destination. The first component counts transfers. -/
private def flush : Word → Word → ℕ × Word
  | [], out => (0,out)
  | b::rev, out =>
    let r := flush rev (b::out)
    (r.1+1,r.2)

private theorem flush_spec (rev out : Word) : flush rev out = (rev.length,rev.reverse ++ out) := by
  induction rev generalizing out with
  | nil => rfl
  | cons b rev ih => simp [flush,ih,List.reverse_cons,List.append_assoc]

private def push (b : Option Bool) (rev : Word) : Word :=
  match b with
  | none => rev
  | some v => v::rev

private theorem push_reverse (b : Option Bool) (rev : Word) :
    (push b rev).reverse = rev.reverse ++ b.toList := by
  cases b <;> simp [push,List.reverse_cons]

private theorem push_length (b : Option Bool) (rev : Word) :
    (push b rev).length = rev.length + b.toList.length := by
  cases b <;> simp [push]

/-- Execute pending jobs. The counter is instrumentation, incremented once
per expansion and once per output transfer. No output-size calculation is
needed to start the interpreter. -/
def run (pending : List Job) (rev : Word) : ℕ × Word :=
  match pending with
  | [] => flush rev []
  | j::tail =>
    let e := expand j
    let r := run (e.1 ++ tail) (push e.2 rev)
    (r.1+1,r.2)
termination_by clock pending
decreasing_by exact decreasing _ _

private theorem run_spec (pending : List Job) (rev : Word) :
    run pending rev = (clock pending + rev.length + (pending.flatMap word).length,
      rev.reverse ++ pending.flatMap word) := by
  cases pending with
  | nil => simp [run, flush_spec, clock]
  | cons j tail =>
    rw [run]
    have ih := run_spec ((expand j).1 ++ tail) (push (expand j).2 rev)
    rw [ih]
    have hword := expansion_word j
    have hwlen := congrArg List.length hword
    have hclock := expansion_ticks j
    apply Prod.ext
    · simp only [List.flatMap_cons, List.flatMap_append, List.length_append, push_length,
        Prod.fst, clock, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at *
      omega
    · simp only [Prod.snd, push_reverse, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [← hword, List.append_assoc]
termination_by clock pending
decreasing_by exact decreasing _ _

private theorem term_bound (t : StoredTerm) : termTicks t ≤ 4*(termWord t).length := by
  induction t <;> simp [termTicks,termWord,numberTicks,field] at * <;> omega

private theorem formula_bound (f : StoredFormula) : formulaTicks f ≤ 4*(formulaWord f).length := by
  cases f with
  | bot => simp [formulaTicks,formulaWord,numberTicks,field] <;> omega
  | eq a b | le a b =>
    have ha := term_bound a
    have hb := term_bound b
    simp [formulaTicks,formulaWord,numberTicks,field] <;> omega
  | neg a =>
    have ha := formula_bound a
    simp [formulaTicks,formulaWord,numberTicks,field] <;> omega
  | conj a b | disj a b =>
    have ha := formula_bound a
    have hb := formula_bound b
    simp [formulaTicks,formulaWord,numberTicks,field] <;> omega
  | ex ds a =>
    have ha := formula_bound a
    simp [formulaTicks,formulaWord,numberTicks,field] <;> omega

/-- Operate on the actual rational-coefficient syntax and return the
serialization-stage transition count and the emitted binary word. -/
def serialize (f : Formula) : ℕ × Word := run [.formula (storeFormula f)] []

theorem serialize_correct (f : Formula) : (serialize f).2 = formulaCode f := by
  simp [serialize, run_spec, word, stored_formula_word]

/-- At most five pending-stack/output transitions are used per encoded bit.
The representation map `storeFormula` is the input convention of this bound. -/
theorem serialize_time (f : Formula) : (serialize f).1 ≤ 5*(formulaCode f).length := by
  have h := formula_bound (storeFormula f)
  rw [stored_formula_word] at h
  simp [serialize,run_spec,clock,word,weight,stored_formula_word] <;> omega

/-- The serializer's executed transition count is polynomial in the original
voxel input length when its supplied tree is the actual search sentence. -/
theorem sentence_serializer_time :
    ∃ C : ℕ, ∀ s : List Z3, (serialize (Search.sentence s)).1 ≤
      C*((voxelsCode s).length+1)^153 := by
  obtain ⟨C,h⟩ := sentence_encoding_polynomial
  refine ⟨5*C, fun s => ?_⟩
  calc
    _ ≤ 5*(formulaCode (Search.sentence s)).length := serialize_time _
    _ ≤ 5*(C*((voxelsCode s).length+1)^153) := Nat.mul_le_mul_left _ (h s)
    _ = _ := by ring

end IsohedralPolycube.PrefixWriter
