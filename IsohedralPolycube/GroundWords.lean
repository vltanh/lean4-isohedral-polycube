module

public import IsohedralPolycube.CarryTape

@[expose] public section
namespace IsohedralPolycube.GroundWords
open CarryTape

/-- Spaces of given width, least significant bit first. -/
def zero (n : ℕ) : Word := List.replicate n false

theorem zero_value (n : ℕ) : value (zero n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero,List.replicate_succ,value,digit] at ih ⊢; omega

theorem value_append (x y : Word) : value (x++y)=value x+2^x.length*value y := by
  induction x with
  | nil => simp [value]
  | cons a x ih => simp [value,ih,pow_succ]; ring

theorem value_bound (w : Word) : value w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [value,digit,pow_succ] <;> omega

theorem take_exact {k : ℕ} {w : Word} (h : value w<2^k) : value (w.take k)=value w := by
  by_cases hk : w.length ≤ k
  · simp [List.take_of_length_le hk]
  · have decomp := value_append (w.take k) (w.drop k)
    rw [List.take_append_drop] at decomp
    simp only [List.length_take,min_eq_left (by omega : k ≤ w.length)] at decomp
    have drop : value (w.drop k)=0 := by
      by_contra e
      have bound := Nat.mul_le_mul_left (2^k) (show 1 ≤ value (w.drop k) by omega)
      omega
    simp [drop] at decomp
    exact decomp.symm

def pad (n : ℕ) (w : Word) := w ++ zero (n-w.length)

@[simp] theorem pad_value (n : ℕ) (w : Word) : value (pad n w)=value w := by
  simp [pad,value_append,zero_value]

theorem pad_len (n : ℕ) (w : Word) (h : w.length ≤ n) : (pad n w).length=n := by
  simp [pad,zero]; omega

def cols (x y : Word) := let n := max x.length y.length; (pad n x).zip (pad n y)
def add (x y : Word) : Word := (result (cols x y)).reverse

theorem add_value (x y : Word) : value (add x y)=value x+value y := by
  let n := max x.length y.length
  have e : (pad n x).length=(pad n y).length :=
    (pad_len n x (le_max_left _ _)).trans (pad_len n y (le_max_right _ _)).symm
  have z {A B} (xs : List A) (ys : List B) (h : xs.length=ys.length) :
      (xs.zip ys).map Prod.fst=xs ∧ (xs.zip ys).map Prod.snd=ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a xs ih => cases ys with
      | nil => simp at h
      | cons b ys => obtain ⟨l,r⟩ := ih ys (by simpa using h); simp [l,r]
  rw [add,result_correct]
  obtain ⟨l,r⟩ := z _ _ e
  simp only [cols, ← show n = max x.length y.length from rfl, l, r, pad_value]

theorem add_len (x y : Word) : (add x y).length=max x.length y.length+1 := by
  have l (b : Bool) (w : List Column) : (lowDigits b w).length=w.length := by
    induction w generalizing b with
    | nil => rfl
    | cons p w ih => simp [lowDigits,ih]
  simp [add,result,l,cols,pad_len _ x (le_max_left _ _),pad_len _ y (le_max_right _ _)]

/-- The recursion writes exactly one bit of width per multiplier bit.
The top carry can be dropped because both factors fit their input widths. -/
def mul : Word → Word → Word
  | [],y => zero y.length
  | b::xs,y => (add (if b then y else zero y.length) (false::mul xs y)).take (xs.length+1+y.length)

theorem mul_len (x y : Word) : (mul x y).length=x.length+y.length := by
  induction x with
  | nil => simp [mul,zero]
  | cons b x ih => cases b <;> simp [mul,zero,add_len,ih] <;> omega

theorem mul_value (x y : Word) : value (mul x y)=value x*value y := by
  induction x with
  | nil => simp [mul,zero_value,value]
  | cons b x ih =>
    have size : value (b::x)*value y < 2^(x.length+1+y.length) := by
      rw [pow_add]
      calc
        _ ≤ value (b::x)*2^y.length := Nat.mul_le_mul_left _ (Nat.le_of_lt (value_bound y))
        _ < _ := Nat.mul_lt_mul_of_pos_right (value_bound (b::x)) (by positivity)
    have sum : value (add (if b then y else zero y.length) (false::mul x y))=value (b::x)*value y := by
      cases b <;> simp [add_value,zero_value,value,digit,ih] <;> ring
    have cap : value (add (if b then y else zero y.length) (false::mul x y))<2^(x.length+1+y.length) := by
      rw [sum]; exact size
    exact (take_exact cap).trans sum

/-- Non-normalized nonnegative fields encode (positive-negative)/denominator.
The formulas for addition, multiplication and comparison require only
unsigned schoolbook multiplication, full adders and a magnitude comparison. -/
structure Fraction where
  pos : Word
  neg : Word
  den : Word

def Fraction.width (q : Fraction) := max q.pos.length (max q.neg.length q.den.length)
def Fraction.num (q : Fraction) : ℤ := (value q.pos : ℤ)-value q.neg
noncomputable def Fraction.val (q : Fraction) : ℝ := (q.num : ℝ)/(value q.den : ℝ)
def Fraction.valid (q : Fraction) := 0<value q.den

def literal (negative : Bool) (mag den : Word) : Fraction :=
  if negative then ⟨[],mag,den⟩ else ⟨mag,[],den⟩
def atom (q : ℚ) := literal (decide (q.num<0)) (bits q.num.natAbs) (bits q.den)
def plus (a b : Fraction) : Fraction :=
  ⟨add (mul a.pos b.den) (mul b.pos a.den),add (mul a.neg b.den) (mul b.neg a.den),mul a.den b.den⟩
def times (a b : Fraction) : Fraction :=
  ⟨add (mul a.pos b.pos) (mul a.neg b.neg),add (mul a.pos b.neg) (mul a.neg b.pos),mul a.den b.den⟩

theorem atom_good (q : ℚ) : (atom q).valid ∧ (atom q).val=q := by
  have hn (z : ℤ) : (literal (decide (z<0)) (bits z.natAbs) (bits q.den)).num=z := by
    cases z with
    | ofNat n =>
      simp [Fraction.num, literal, bits_value, value, not_lt.mpr (Int.natCast_nonneg n)]
    | negSucc n =>
      simp only [Fraction.num, literal, Int.negSucc_lt_zero, decide_true, ite_true,
        Int.natAbs_negSucc, value, bits_value]
      exact (Int.negSucc_eq n).symm
  have den : (atom q).den=bits q.den := by unfold atom literal; split <;> rfl
  refine ⟨by simp [Fraction.valid,den,bits_value,Nat.pos_of_ne_zero q.den_nz],?_⟩
  rw [Fraction.val,den,bits_value,show (atom q).num=q.num from hn _]
  exact_mod_cast q.num_div_den

theorem plus_good {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    (plus a b).valid ∧ (plus a b).val=a.val+b.val := by
  have da : (value a.den : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have db : (value b.den : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hb)
  constructor
  · simpa [plus,Fraction.valid,mul_value] using Nat.mul_pos ha hb
  · simp [plus,Fraction.val,Fraction.num,add_value,mul_value]; field_simp; ring

theorem times_good {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    (times a b).valid ∧ (times a b).val=a.val*b.val := by
  have da : (value a.den : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have db : (value b.den : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hb)
  constructor
  · simpa [times,Fraction.valid,mul_value] using Nat.mul_pos ha hb
  · simp [times,Fraction.val,Fraction.num,add_value,mul_value]; field_simp; ring

theorem widths (a b : Fraction) :
    (plus a b).width ≤ a.width+b.width+1 ∧ (times a b).width ≤ a.width+b.width+1 := by
  simp only [Fraction.width,plus,times,add_len,mul_len]
  omega

/-- At a more significant differing digit replace the previous comparison. -/
def compare (x y : Word) : Ordering :=
  (cols x y).foldl (fun o p => if p.1=p.2 then o else if p.1 then .gt else .lt) .eq

/-- The comparison result records the order of the two values. -/
def rel (o : Ordering) (x y : ℕ) :=
  match o with | .lt => x<y | .eq => x=y | .gt => y<x

theorem compare_rel (x y : Word) : rel (compare x y) (value x) (value y) := by
  let step := fun (o : Ordering) (p : Column) => if p.1=p.2 then o else if p.1 then .gt else .lt
  have scan (cs : List Column) (o : Ordering) (a b k : ℕ) (hk : 0<k)
      (ha : a<k) (hb : b<k) (h : rel o a b) :
      rel (cs.foldl step o) (a+k*value (cs.map Prod.fst)) (b+k*value (cs.map Prod.snd)) := by
    induction cs generalizing o a b k with
    | nil => simpa [value] using h
    | cons p cs ih =>
      obtain ⟨i,j⟩ := p
      have head : rel (step o (i,j)) (a+k*digit i) (b+k*digit j) := by
        cases i <;> cases j <;> cases o <;> simp_all [step,rel,digit] <;> omega
      have run := ih (step o (i,j)) (a+k*digit i) (b+k*digit j) (2*k) (by omega)
        (by cases i <;> simp [digit] <;> omega) (by cases j <;> simp [digit] <;> omega) head
      simpa [value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm] using run
  have e := scan (cols x y) .eq 0 0 1 (by decide) (by decide) (by decide) rfl
  have proj (a b : Word) (h : a.length=b.length) :
      (a.zip b).map Prod.fst=a ∧ (a.zip b).map Prod.snd=b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons x a ih => cases b with
      | nil => simp at h
      | cons y b => obtain ⟨l,r⟩ := ih b (by simpa using h); simp [l,r]
  have h := proj (pad (max x.length y.length) x) (pad (max x.length y.length) y)
    ((pad_len _ x (le_max_left _ _)).trans (pad_len _ y (le_max_right _ _)).symm)
  simpa only [cols,h.1,h.2,pad_value,Nat.zero_add,Nat.one_mul,compare,step] using e

def test (eq : Bool) (a b : Fraction) : Bool :=
  let l := add (mul a.pos b.den) (mul b.neg a.den)
  let r := add (mul b.pos a.den) (mul a.neg b.den)
  if eq then compare l r == .eq else compare l r != .gt

theorem test_spec (eq : Bool) {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    test eq a b=true ↔ (if eq then a.val=b.val else a.val ≤ b.val) := by
  let l := add (mul a.pos b.den) (mul b.neg a.den)
  let r := add (mul b.pos a.den) (mul a.neg b.den)
  have da : (0:ℝ)<value a.den := by exact_mod_cast ha
  have db : (0:ℝ)<value b.den := by exact_mod_cast hb
  have delta : (value l : ℝ)-value r =
      (a.num : ℝ)*value b.den - (b.num : ℝ)*value a.den := by
    simp [l,r,Fraction.num,add_value,mul_value]; ring
  have crossEq : a.val=b.val ↔ value l=value r := by
    rw [Fraction.val,Fraction.val,div_eq_div_iff (ne_of_gt da) (ne_of_gt db)]
    constructor
    · intro h
      have e : (value l : ℝ)=value r := by linarith
      exact_mod_cast e
    · intro h
      have e : (value l : ℝ)=value r := by exact_mod_cast h
      linarith
  have crossLe : a.val ≤ b.val ↔ value l ≤ value r := by
    rw [Fraction.val,Fraction.val,div_le_div_iff₀ da db]
    constructor
    · intro h
      have e : (value l : ℝ) ≤ value r := by linarith
      exact_mod_cast e
    · intro h
      have e : (value l : ℝ) ≤ value r := by exact_mod_cast h
      linarith
  change (if eq then compare l r == .eq else compare l r != .gt)=true ↔ _
  have h := compare_rel l r
  cases eq
  · cases o : compare l r <;> rw [o] at h <;> simp_all [rel]
    all_goals omega
  · cases o : compare l r <;> rw [o] at h <;> simp_all [rel] <;> omega

end IsohedralPolycube.GroundWords
