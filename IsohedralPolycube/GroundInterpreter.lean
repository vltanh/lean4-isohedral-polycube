module

public import IsohedralPolycube.GroundWords
public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.GroundFormula

@[expose] public section
namespace IsohedralPolycube.GroundInterpreter
open NativeSyntax Search GroundWords
open Search.Projection.Parametric

def field (k : ℕ) : Word → Word×Word
  | [] => ([],[])
  | true::bs => field (k+1) bs
  | false::bs => (bs.take k,bs.drop k)

theorem field_header (k n : ℕ) (w : Word) :
    field k (List.replicate n true ++ false::w)=(w.take (k+n),w.drop (k+n)) := by
  induction n generalizing k with
  | zero => simp [field]
  | succ n ih => simp [List.replicate_succ, field, ih, Nat.add_left_comm, Nat.add_comm]

theorem field_literal (n : ℕ) (rest : Word) : field 0 (natCode n++rest)=(bits n,rest) := by
  simp [natCode,List.append_assoc,field_header]

def readRat : Word → Fraction
  | [] => literal false [] []
  | b::r => let (mag,rest) := field 0 r; literal b mag (field 0 rest).1

theorem read_literal (q : ℚ) : readRat (intCode q.num++natCode q.den)=atom q := by
  have last : field 0 (natCode q.den)=(bits q.den,[]) := by simpa using field_literal q.den []
  simp [intCode,readRat,field_literal,atom,last]

def evalTerm : Term → Fraction
  | .var _ => atom 0 | .const q => atom q
  | .add a b => plus (evalTerm a) (evalTerm b)
  | .mul a b => times (evalTerm a) (evalTerm b)

theorem eval_value (t : Term) : (evalTerm t).valid ∧ (evalTerm t).val=(rationalValue t : ℚ) := by
  induction t with
  | var i => simpa [evalTerm,rationalValue] using atom_good 0
  | const q => exact atom_good q
  | add a b ih jh =>
    obtain ⟨good,eq⟩ := plus_good ih.1 jh.1
    exact ⟨good,by simpa [evalTerm,rationalValue,ih.2,jh.2] using eq⟩
  | mul a b ih jh =>
    obtain ⟨good,eq⟩ := times_good ih.1 jh.1
    exact ⟨good,by simpa [evalTerm,rationalValue,ih.2,jh.2] using eq⟩

theorem eval_test (b : Bool) (x y : Term) : test b (evalTerm x) (evalTerm y)=
    if b then decide (rationalValue x=rationalValue y) else decide (rationalValue x ≤ rationalValue y) := by
  have h := test_spec b (eval_value x).1 (eval_value y).1
  rw [(eval_value x).2,(eval_value y).2] at h
  cases b <;> apply Bool.eq_iff_iff.mpr <;> simpa using h

structure State where
  payload : Word
  nums : List Fraction
  bools : List Bool

def empty : State := ⟨[],[],[]⟩

def binary (f : Fraction → Fraction → Fraction) : List Fraction → List Fraction
  | a::b::r => f a b::r | r => r

def bin (f : Bool → Bool → Bool) : List Bool → List Bool
  | a::b::r => f a b::r | r => r

def step (t : Token) (s : State) : State :=
  match t with
  | .bit b => {s with payload:=b::s.payload}
  | .rat => {s with payload:=[],nums:=readRat s.payload::s.nums}
  | .var _ => {s with nums:=atom 0::s.nums}
  | .add => {s with nums:=binary plus s.nums}
  | .mul => {s with nums:=binary times s.nums}
  | .atom eq => match s.nums with
    | a::b::r => {s with nums:=r,bools:=test eq a b::s.bools}
    | _ => s
  | .bot => {s with bools:=false::s.bools}
  | .neg => match s.bools with | a::r => {s with bools := (!a) :: r} | _ => s
  | .conj => {s with bools:=bin (·&&·) s.bools}
  | .disj => {s with bools:=bin (·||·) s.bools}
  | .ex _ => {s with bools:=false::s.bools.tail}
  | _ => s

def run (w : List Token) (s : State) := w.foldr step s

@[simp] theorem run_nil (s : State) : run [] s = s := rfl

theorem run_cons (t : Token) (ts : List Token) (s : State) :
    run (t :: ts) s = step t (run ts s) := rfl

theorem run_append (ts us : List Token) (s : State) :
    run (ts ++ us) s = run ts (run us s) := List.foldr_append ..

theorem literal_run (xs : Word) (s : State) : run (xs.map Token.bit) s={s with payload:=xs++s.payload} := by
  induction xs with
  | nil => rfl
  | cons b r ih => simp [run] at ih ⊢; rw [ih]; rfl

set_option maxRecDepth 2048 in
theorem term_run (t : Term) (ns : List Fraction) (bs : List Bool) :
    run (term t) ⟨[],ns,bs⟩=⟨[],evalTerm t::ns,bs⟩ := by
  induction t generalizing ns with
  | var i => rfl
  | const q =>
    rw [term, run_cons, literal_run]
    change (⟨[], readRat ((intCode q.num ++ natCode q.den) ++ []) :: ns, bs⟩ : State) =
      ⟨[], atom q :: ns, bs⟩
    rw [List.append_nil, read_literal]
  | add a b ih jh | mul a b ih jh =>
    rw [term, run_cons, run_append, jh, ih]
    rfl

set_option maxRecDepth 2048 in
theorem form_run (f : Formula) (ns : List Fraction) (bs : List Bool) :
    run (form f) ⟨[],ns,bs⟩=⟨[],ns,rationalTest f::bs⟩ := by
  induction f generalizing bs with
  | bot => rfl
  | eq a b | le a b =>
    rw [form, run_append, run_append]
    rw [run_cons, run_cons, run_cons, run_nil]
    have endAtom : step .endAtom ⟨[], ns, bs⟩ = ⟨[], ns, bs⟩ := rfl
    rw [endAtom, term_run]
    have between : step .between ⟨[], evalTerm b :: ns, bs⟩ =
        ⟨[], evalTerm b :: ns, bs⟩ := rfl
    rw [between, term_run]
    change (⟨[], ns, test _ (evalTerm a) (evalTerm b) :: bs⟩ : State) = _
    rw [eval_test]
    rfl
  | neg f ih =>
    change step .neg (run (form f) _) = _
    rw [ih]; rfl
  | conj a b ih jh | disj a b ih jh =>
    rw [form, run_cons, run_append, jh, ih]
    rfl
  | ex i f ih =>
    change step (.ex (index i)) (run (form f++[.endEx]) ⟨[],ns,bs⟩)=_
    simp only [run,List.foldr_append,List.foldr_cons,List.foldr_nil] at ih ⊢
    rw [show step .endEx ⟨[],ns,bs⟩=⟨[],ns,bs⟩ from rfl,ih]
    rfl

def mass (s : State) := s.payload.length+(s.nums.map (fun q => q.width+1)).sum+s.bools.length

theorem size_field (w : Word) (k : ℕ) :
    (field k w).1.length+(field k w).2.length ≤ w.length := by
  induction w generalizing k with
  | nil => simp [field]
  | cons b w ih => cases b <;> simp [field] <;> have := ih (k+1) <;> omega

theorem read_width (w : Word) : (readRat w).width ≤ w.length := by
  cases w with
  | nil => decide
  | cons b w =>
    have a := size_field w 0
    have c := size_field (field 0 w).2 0
    cases b <;> simp [readRat,literal,Fraction.width] <;> omega

set_option maxRecDepth 2048 in
theorem step_mass (t : Token) (s : State) : mass (step t s) ≤ mass s+3 := by
  rcases s with ⟨pay,ns,bs⟩
  have a := read_width pay
  have bitsZero : bits 0 = [] := by rw [bits]; simp
  have bitsOne : bits 1 = [true] := by rw [bits]; norm_num [bitsZero]
  have nz : (atom 0).width ≤ 2 := by
    simp [atom, literal, Fraction.width, bitsZero, bitsOne]
  have unchanged (s : State) : mass s ≤ mass s + 3 := Nat.le_add_right _ _
  have binaryMass (f : Fraction → Fraction → Fraction)
      (bound : ∀ x y, (f x y).width ≤ x.width + y.width + 1) :
      mass ⟨pay, binary f ns, bs⟩ ≤ mass ⟨pay, ns, bs⟩ + 3 := by
    rcases ns with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact unchanged _
    · exact unchanged _
    · have h := bound x y
      change mass ⟨pay, f x y :: rest, bs⟩ ≤ _
      simp only [mass, List.map_cons, List.sum_cons]
      omega
  have boolMass (f : Bool → Bool → Bool) :
      mass ⟨pay, ns, bin f bs⟩ ≤ mass ⟨pay, ns, bs⟩ + 3 := by
    rcases bs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact unchanged _
    · exact unchanged _
    · change mass ⟨pay, ns, f x y :: rest⟩ ≤ _
      simp only [mass, List.length_cons]
      omega
  cases t with
  | pad | zero | between | endAtom | endEx => exact unchanged _
  | bot =>
    change mass ⟨pay, ns, false :: bs⟩ ≤ _
    simp only [mass, List.length_cons]
    omega
  | var _ =>
    change mass ⟨pay, atom 0 :: ns, bs⟩ ≤ _
    simp only [mass, List.map_cons, List.sum_cons]
    omega
  | bit b =>
    change mass ⟨b :: pay, ns, bs⟩ ≤ _
    simp only [mass, List.length_cons]
    omega
  | rat =>
    change mass ⟨[], readRat pay :: ns, bs⟩ ≤ _
    simp only [mass, List.length_nil, List.map_cons, List.sum_cons]
    omega
  | neg =>
    cases bs with
    | nil => exact unchanged _
    | cons b rest =>
      change mass ⟨pay, ns, (!b) :: rest⟩ ≤ _
      simp only [mass, List.length_cons]
      omega
  | ex i =>
    cases bs with
    | nil =>
      change mass ⟨pay, ns, [false]⟩ ≤ _
      simp only [mass, List.length_nil, List.length_cons]
      omega
    | cons b rest =>
      change mass ⟨pay, ns, false :: rest⟩ ≤ _
      simp only [mass, List.length_cons]
      omega
  | conj => exact boolMass (· && ·)
  | disj => exact boolMass (· || ·)
  | add => exact binaryMass plus (fun x y => (widths x y).1)
  | mul => exact binaryMass times (fun x y => (widths x y).2)
  | atom b =>
    rcases ns with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact unchanged _
    · exact unchanged _
    · change mass ⟨pay, rest, test b x y :: bs⟩ ≤ _
      simp only [mass, List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem run_mass (w : List Token) (s : State) : mass (run w s) ≤ mass s+3*w.length := by
  induction w with
  | nil => simp [run]
  | cons a w ih => have lim := step_mass a (run w s); change mass (step a (run w s))≤_
                   simp only [List.length_cons]; omega

end IsohedralPolycube.GroundInterpreter
