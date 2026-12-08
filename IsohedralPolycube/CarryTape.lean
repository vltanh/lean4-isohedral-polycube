module

public import IsohedralPolycube.TwoWayTape

@[expose] public section

namespace IsohedralPolycube.CarryTape

open TwoWay

/-- Each column contains the two operand bits of the same significance;
the least significant pair is first. A zero pair flushes the final carry. -/
abbrev Column := Bool × Bool

def columns (xs : List Column) : Word := xs.flatMap fun p => [p.1,p.2]

def input (xs : List Column) : Word := columns (xs ++ [(false,false)])

def parity (a b c : Bool) := xor (xor a b) c

def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

def lowDigits : Bool → List Column → Word
  | _, [] => []
  | c, (a,b)::xs => parity a b c :: lowDigits (carry a b c) xs

def result (xs : List Column) : Word := (lowDigits false (xs ++ [(false,false)])).reverse

def digit (b : Bool) : ℕ := if b then 1 else 0

/-- Decode a little-endian bit vector, permitting zero padding. -/
def value : Word → ℕ
  | [] => 0
  | b :: bs => digit b + 2*value bs

private theorem carry_identity (a b c : Bool) :
    digit (parity a b c)+2*digit (carry a b c) = digit a+digit b+digit c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem arithmetic (c : Bool) (xs : List Column) :
    value (lowDigits c (xs ++ [(false,false)])) =
      value (xs.map Prod.fst) + value (xs.map Prod.snd) + digit c := by
  induction xs generalizing c with
  | nil => cases c <;> decide
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    have eq := carry_identity a b c
    simp only [List.cons_append,lowDigits,List.map_cons,value,ih]
    omega

theorem result_correct (xs : List Column) : value (result xs).reverse =
    value (xs.map Prod.fst) + value (xs.map Prod.snd) := by
  simpa [result,digit] using arithmetic false xs

private inductive Mode where
  | first (c : Bool)
  | second (a c : Bool)
  deriving Fintype

private def program : Program Mode
  | .first c,some a => .go (.second a c) true none
  | .second a c,some b => .go (.first (carry a b c)) true (some (parity a b c))
  | _,none => .stop

private theorem execution (xs : List Column) (c : Bool) (l o : Word) :
    Run program (.first c) l (columns xs) o (columns xs).length (o ++ lowDigits c xs).reverse := by
  induction xs generalizing c l o with
  | nil => simpa [columns,lowDigits] using
      (Run.stop (p := program) (q := Mode.first c) (l := l) (o := o) rfl)
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    let v := parity a b c
    have tail := ih (carry a b c) (b::a::l) (o++[v])
    have step₂ := Run.right (p := program) (q := Mode.second a c) (q' := .first (carry a b c))
      (l := a::l) (b := b) (e := some v) (o := o) rfl tail
    have step₁ := Run.right (p := program) (q := Mode.first c) (q' := .second a c)
      (l := l) (b := a) (e := none) (o := o) rfl (by simpa using step₂)
    simpa [columns,lowDigits,List.append_assoc,v] using step₁

/-- One fixed machine, for all bit widths and all operand values. The
output is the big-endian sum, padded to the column width plus one. -/
theorem adder_quadratic :
    ∃ m : Machine, ∀ xs : List Column, ∃ k t, k ≤ 6*((input xs).length+1)^2 ∧
      m.Writes 0 (.input (input xs)) k t ∧ t.Agrees (.input (result xs)) := by
  obtain ⟨m,sim⟩ := singleTape_of_run program (.first false)
  refine ⟨m,fun xs => ?_⟩
  have h : Run program (.first false) [] (input xs) [] (input xs).length (result xs) := by
    simpa only [input,result,List.nil_append] using execution (xs++[(false,false)]) false [] []
  obtain ⟨k,hk,t,hw,ha⟩ := sim _ _ _ h
  refine ⟨k,t,hk.trans ?_,hw,ha⟩
  nlinarith [Nat.zero_le ((input xs).length^2)]

theorem adder : PolynomialWriter input result := by
  obtain ⟨m,h⟩ := adder_quadratic
  exact ⟨m,6,2,h⟩

/-- Align two ordinary little-endian magnitude words, supplying only zero
bits beyond the end of the shorter operand. -/
def align : Word → Word → List Column
  | [],ys => ys.map fun b => (false,b)
  | a::as,[] => (a::as).map fun b => (b,false)
  | a::as,b::bs => (a,b)::align as bs

private theorem zeroWords (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, digit, ih]

private theorem align_value (a b : Word) :
    value ((align a b).map Prod.fst) = value a ∧
    value ((align a b).map Prod.snd) = value b := by
  induction a generalizing b with
  | nil => simp [align,List.map_map,Function.comp_def,zeroWords,value]
  | cons x xs ih =>
    cases b with
    | nil => simp [align,List.map_map,Function.comp_def,zeroWords,value,digit]
    | cons y ys =>
      obtain ⟨p,q⟩ := ih ys
      simp only [align,List.map_cons,value,p,q,and_self]

theorem bits_value (n : ℕ) : value (bits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      rw [bits, dite_eq_left rfl]
      rfl
    · have less : n/2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
      rw [bits, dite_eq_right hz, value, ih _ less]
      by_cases odd : n%2=1 <;> simp [digit,odd] <;> omega

def operands (p : ℕ × ℕ) : List Column := align (bits p.1) (bits p.2)

theorem sum_of_operands (p : ℕ × ℕ) :
    value (result (operands p)).reverse = p.1 + p.2 := by
  obtain ⟨l,r⟩ := align_value (bits p.1) (bits p.2)
  rw [result_correct,operands,l,r,bits_value,bits_value]

end IsohedralPolycube.CarryTape
