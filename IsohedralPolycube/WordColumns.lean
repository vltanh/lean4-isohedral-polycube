module

public import IsohedralPolycube.GroundWords

@[expose] public section
namespace IsohedralPolycube.WordMachine
open CarryTape GroundWords

theorem cols_align (x y : Word) : cols x y=align x y := by
  have left (s : Word) : (List.replicate s.length false).zip s=s.map (fun a => (false,a)) := by
    induction s with
    | nil => rfl
    | cons a s ih => simp [List.replicate_succ,ih]
  have right (s : Word) : s.zip (List.replicate s.length false)=s.map (fun a => (a,false)) := by
    induction s with
    | nil => rfl
    | cons a s ih => simp [List.replicate_succ,ih]
  have pad_cons (n : ℕ) (a : Bool) (w : Word) : pad (n+1) (a::w)=a::pad n w := by
    simp [pad,Nat.succ_sub_succ]
  induction x generalizing y with
  | nil => simpa [cols,align,pad,zero] using left y
  | cons a x ih =>
    cases y with
    | nil => simpa [cols,align,pad,zero] using right (a::x)
    | cons b y =>
      change (pad (max (x.length+1) (y.length+1)) (a::x)).zip
        (pad (max (x.length+1) (y.length+1)) (b::y))=(a,b)::align x y
      simp only [Nat.succ_max_succ,pad_cons,List.zip_cons_cons]
      exact congrArg ((a,b)::·) (ih y)

def lastCarry (c : Bool) (cs : List Column) := cs.foldl (fun z v => carry v.1 v.2 z) c

def orderBit (eq : Bool) (o : Ordering) := if eq then o == .eq else o != .gt

def nextBit (eq old a b : Bool) := if a=b then old else !eq && !a

def verdict (eq old : Bool) (cs : List Column) :=
  cs.foldl (fun z v => nextBit eq z v.1 v.2) old

theorem add_columns (x y : Word) :
    add x y=lowDigits false (align x y) ++ [lastCarry false (align x y)] := by
  have go (cs : List Column) (c : Bool) :
      lowDigits c (cs++[(false,false)])=lowDigits c cs ++ [lastCarry c cs] := by
    induction cs generalizing c with
    | nil => cases c <;> rfl
    | cons p cs ih => cases p with | mk a b => exact congrArg (parity a b c :: ·) (ih _)
  simp [add,result,cols_align,go]

theorem verdict_computes (eq : Bool) (x y : Word) :
    verdict eq true (align x y)=orderBit eq (GroundWords.compare x y) := by
  let step := fun (o : Ordering) (p : Column) => if p.1=p.2 then o else if p.1 then .gt else .lt
  have go (cs : List Column) (o : Ordering) :
      verdict eq (orderBit eq o) cs=orderBit eq (cs.foldl step o) := by
    induction cs generalizing o with
    | nil => rfl
    | cons p cs ih =>
      obtain ⟨a,b⟩ := p
      have h : nextBit eq (orderBit eq o) a b=orderBit eq (step o (a,b)) := by
        cases eq <;> cases a <;> cases b <;> cases o <;> rfl
      change verdict eq (nextBit eq (orderBit eq o) a b) cs =
        orderBit eq (cs.foldl step (step o (a, b)))
      rw [h]
      exact ih _
  have initial : orderBit eq .eq = true := by cases eq <;> rfl
  simpa only [initial, GroundWords.compare, cols_align, step] using go (align x y) .eq

theorem low_len (c : Bool) (cs : List Column) : (lowDigits c cs).length=cs.length := by
  induction cs generalizing c with
  | nil => rfl
  | cons p cs ih => cases p; exact congrArg Nat.succ (ih _)

theorem align_len (x y : Word) : (align x y).length=max x.length y.length := by
  rw [← cols_align]
  simp [cols,pad_len _ x (le_max_left _ _),pad_len _ y (le_max_right _ _)]

theorem align_mask (on : Bool) (x y : Word) :
    (align x y).map (fun p => (p.1,on && p.2)) = align x (if on then y else zero y.length) := by
  induction x generalizing y with
  | nil =>
    cases on <;> simp [align,zero,List.map_map,Function.comp_def]
  | cons a x ih =>
    cases y with
    | nil => cases on <;> simp [align,zero,List.map_map,Function.comp_def]
    | cons b y => cases on <;> simpa [align,zero,List.replicate_succ] using ih y

theorem align_swap (x y : Word) : (align x y).map Prod.swap=align y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [align,List.map_map,Function.comp_def]
  | cons a x ih => cases y with
    | nil => simp [align,List.map_map,Function.comp_def]
    | cons b y => simp [align,ih]

theorem sum_swap (c : Bool) (cs : List Column) :
    lowDigits c (cs.map Prod.swap)=lowDigits c cs := by
  induction cs generalizing c with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> cases c <;> simp [lowDigits,parity,carry,ih]

def productStep (on : Bool) (acc y : Word) :=
  lowDigits false ((align (false::acc) y).map (fun p => (p.1,on && p.2)))

theorem product_step (on : Bool) (x y : Word) :
    productStep on (mul x y) y=mul (on::x) y := by
  let u := if on then y else zero y.length
  let v := false::mul x y
  have h : (align u v).length=x.length+1+y.length := by
    have l : u.length=y.length := by cases on <;> simp [u,zero]
    rw [align_len,l]
    simp only [v,List.length_cons,mul_len]; omega
  change lowDigits false _=(add u v).take _
  rw [add_columns,← h,← low_len false (align u v),List.take_left]
  rw [align_mask,← align_swap u v,sum_swap]

theorem product_run (x y : Word) :
    x.reverse.foldl (fun acc b => productStep b acc y) (zero y.length)=mul x y := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [List.reverse_cons,List.foldl_append,ih,product_step]

end IsohedralPolycube.WordMachine
