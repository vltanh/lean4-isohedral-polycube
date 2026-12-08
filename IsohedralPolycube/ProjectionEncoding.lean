module

public import IsohedralPolycube.ProjectionSize
public import IsohedralPolycube.EncodedSize

@[expose] public section
namespace IsohedralPolycube.Search.Projection

/-! Count all bits of polynomial leaves and Boolean constructors during
projection. The constants absorb the literal encodings of 0, 1, −1 and 2. -/
private def bitsOf (t : Term) := (termCode t).length

private def Aff.cost : Aff → ℕ
  | .param t => bitsOf t + 32
  | .coord _ => 32
  | .add a b => a.cost+b.cost+32
  | .scale t a => bitsOf t+a.cost+32

private def Matrix.cost : Matrix → ℕ
  | .bot => 32
  | .le a => a.cost+32
  | .neg f => f.cost+32
  | .conj f g | .disj f g => f.cost+g.cost+32

private theorem fixed_bits : bitsOf (.const 0) ≤ 16 ∧ bitsOf (.const 1) ≤ 16 ∧
    bitsOf (.const (-1)) ≤ 16 ∧ bitsOf (.const 2) ≤ 16 := by
  norm_num [bitsOf, termCode, intCode, natCode, bits]

private theorem tag_bits (j : ℕ) (h : j ≤ 6) : 0 < (natCode j).length ∧ (natCode j).length ≤ 16 := by
  interval_cases j <;> norm_num [natCode, bits]

private theorem add_bits (a b : Term) : bitsOf (.add a b) = bitsOf a+bitsOf b+2 := by
  simp [bitsOf,termCode]
private theorem mul_bits (a b : Term) : bitsOf (.mul a b) = bitsOf a+bitsOf b+2 := by
  simp [bitsOf,termCode]

private theorem Aff.cost_lo (a : Aff) : 32 ≤ a.cost := by cases a <;> simp [cost]
private theorem Matrix.cost_lo (f : Matrix) : 32 ≤ f.cost := by cases f <;> simp [cost]

private theorem Aff.slope_bits (a : Aff) (i : ℕ) : bitsOf (a.slope i) ≤ a.cost := by
  induction a with
  | param t => change bitsOf (.const 0) ≤ _; have := fixed_bits.1; simp [cost]; omega
  | coord j => by_cases h : j=i <;> simp only [slope,h,if_true,if_false,cost]
               all_goals obtain ⟨hc,hd,_,_⟩ := fixed_bits; omega
  | add a b ha hb => simp only [slope,add_bits,cost]; omega
  | scale t a ha => simp only [slope,mul_bits,cost]; omega

private theorem Aff.drop_cost (a : Aff) (i : ℕ) : (a.drop i).cost ≤ a.cost + a.cost := by
  induction a with
  | param t => simp [drop,cost]
  | coord j => by_cases h : j=i <;> simp only [drop,h,if_true,if_false,cost]
               all_goals obtain ⟨hc,hd,_,_⟩ := fixed_bits; omega
  | add a b ha hb => simp only [drop,cost]; omega
  | scale t a ha => simp only [drop,cost]; omega

private theorem Aff.emit_bits (a : Aff) : bitsOf a.emit ≤ a.cost := by
  induction a with
  | param t => simp [emit,cost]
  | coord j => exact fixed_bits.1.trans (show 16 ≤ 32 by decide)
  | add a b ha hb => simp only [emit,add_bits,cost]; omega
  | scale t a ha => simp only [emit,mul_bits,cost]; omega

private theorem Matrix.emit_bits (f : Matrix) : (formulaCode f.emit).length ≤ f.cost := by
  induction f with
  | bot => exact (tag_bits 0 (by decide)).2.trans (by decide)
  | le a =>
    have := a.emit_bits; have hz := fixed_bits.1; have ht := (tag_bits 2 (by decide)).2
    change (formulaCode (.le a.emit (.const 0))).length ≤ _
    simp only [formulaCode,List.length_append,Matrix.cost,bitsOf] at *; omega
  | neg f ih =>
    have ht := (tag_bits 3 (by decide)).2
    simp only [emit,formulaCode,List.length_append,cost] at *; omega
  | conj f g ih jh =>
    have ht := (tag_bits 4 (by decide)).2
    simp only [emit,formulaCode,List.length_append,cost] at *; omega
  | disj f g ih jh =>
    have ht := (tag_bits 5 (by decide)).2
    simp only [emit,formulaCode,List.length_append,cost] at *; omega

private def SmallFrac (M : ℕ) (s : Fraction) := s.num.cost ≤ M ∧ bitsOf s.den ≤ M

private theorem root_budget (i : ℕ) (a : Aff) : SmallFrac (8*a.cost) (root i a) := by
  have := a.slope_bits i
  have := a.drop_cost i
  have := a.cost_lo
  have := fixed_bits.2.2.1
  simp only [SmallFrac,root,Aff.cost,mul_bits]
  constructor <;> omega

private theorem roots_budget (i : ℕ) (f : Matrix) (s : Fraction) (hs : s ∈ f.roots i) :
    SmallFrac (8*f.cost) s := by
  induction f with
  | bot => simp [Matrix.roots] at hs
  | le a =>
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨hn,hd⟩ := root_budget i a
    constructor <;> simp only [Matrix.cost] <;> omega
  | neg f ih =>
    obtain ⟨hn,hd⟩ := ih hs
    constructor <;> simp only [Matrix.cost] <;> omega
  | conj f g ih jh | disj f g ih jh =>
    rcases List.mem_append.mp hs with h|h
    · obtain ⟨hn,hd⟩ := ih h
      constructor <;> simp only [Matrix.cost] <;> omega
    · obtain ⟨hn,hd⟩ := jh h
      constructor <;> simp only [Matrix.cost] <;> omega

private theorem sample_budget (i : ℕ) (f : Matrix) (s : Fraction) (h : s ∈ samples (f.roots i)) :
    SmallFrac (64*f.cost) s := by
  have lo := f.cost_lo
  obtain ⟨c0,c1,cm,c2⟩ := fixed_bits
  simp only [samples,List.mem_append,List.mem_singleton,List.mem_map,List.mem_flatMap] at h
  rcases h with ((((rfl | h) | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩) | ⟨a,ha,b,hb,rfl⟩)
  · constructor <;> simp only [origin,Aff.cost] <;> omega
  · obtain ⟨hn,hd⟩ := roots_budget i f s h
    constructor <;> omega
  · obtain ⟨hn,hd⟩ := roots_budget i f a ha
    constructor <;> simp only [shift,Aff.cost,mul_bits] <;> omega
  · obtain ⟨hn,hd⟩ := roots_budget i f a ha
    constructor <;> simp only [shift,Aff.cost,mul_bits] <;> omega
  · obtain ⟨an,ad⟩ := roots_budget i f a ha
    obtain ⟨bn,bd⟩ := roots_budget i f b hb
    constructor <;> simp only [mid,Aff.cost,mul_bits] <;> omega

private theorem sub_budget (f : Matrix) (i : ℕ) (s : Fraction) (M : ℕ) (hs : SmallFrac M s) :
    (f.substitute i s).cost ≤ (2*M+160)*f.cost := by
  obtain ⟨sn,sd⟩ := hs
  induction f with
  | bot => simp [Matrix.substitute,Matrix.cost]
  | le a =>
    have ha := a.cost_lo
    have hd := a.drop_cost i
    have hc := a.slope_bits i
    simp only [Matrix.substitute,Matrix.cost,Aff.cost]
    nlinarith [Nat.mul_le_mul_left (2*M+160) ha,Nat.zero_le (M*a.cost)]
  | neg f ih => simp only [Matrix.substitute,Matrix.cost,Nat.mul_add]; omega
  | conj f g ih jh | disj f g ih jh => simp only [Matrix.substitute,Matrix.cost,Nat.mul_add]; omega

private theorem roots_le_cost (f : Matrix) (i : ℕ) : (f.roots i).length ≤ f.cost := by
  induction f <;> simp_all [Matrix.roots,Matrix.cost] <;> omega

private theorem rows_length (rs : List Fraction) : (samples rs).length = 1+3*rs.length+rs.length^2 := by
  have aux (xs : List Fraction) : (xs.flatMap (fun a => rs.map (mid a))).length = xs.length*rs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [samples,List.length_append,List.length_cons,List.length_nil,List.length_map,aux]; ring

private theorem elim_budget (f : Matrix) (i : ℕ) : (f.elim i).cost ≤ f.cost^8 := by
  let N := f.cost
  let xs := samples (f.roots i)
  have big : 32 ≤ N := f.cost_lo
  have one (s : Fraction) (hs : s ∈ xs) : (f.guarded i s).cost+32 ≤ 256*N^2 := by
    have b := sample_budget i f s hs
    have sub := sub_budget f i s _ b
    have den := b.2
    change bitsOf s.den + 32 + 32 + 32 + (f.substitute i s).cost + 32 + 32 ≤ _
    change (f.substitute i s).cost ≤ (2*(64*N)+160)*N at sub
    change bitsOf s.den ≤ 64*N at den
    nlinarith [Nat.mul_le_mul_left N big]
  have fold (l : List Fraction) (hl : ∀ s ∈ l, s ∈ xs) :
      (l.foldr (fun s g => Matrix.disj (f.guarded i s) g) .bot).cost ≤ 32+l.length*(256*N^2) := by
    induction l with
    | nil => simp [Matrix.cost]
    | cons s l ih =>
      have a := one s (hl s (by simp))
      have b := ih (fun t ht => hl t (by simp [ht]))
      simp only [List.foldr_cons, Matrix.cost]
      rw [List.length_cons, Nat.succ_mul]
      omega
  have h := fold xs (fun _ h => h)
  have r : (f.roots i).length ≤ N := roots_le_cost f i
  have len : xs.length ≤ 2*N^2 := by
    rw [show xs.length=1+3*(f.roots i).length+(f.roots i).length^2 from rows_length _]
    have sqle := Nat.pow_le_pow_left r 2
    nlinarith [Nat.mul_le_mul_left N big]
  have hi : 32+xs.length*(256*N^2) ≤ 32+512*N^4 := by
    nlinarith [Nat.mul_le_mul_right (256*N^2) len]
  have n4 : 513 ≤ N^4 := (show 513 ≤ 32^4 by decide).trans (Nat.pow_le_pow_left big _)
  have fit : 32+512*N^4 ≤ N^8 := by
    have hp := Nat.mul_le_mul_right (N^4) n4
    nlinarith [hp]
  exact h.trans (hi.trans fit)

private theorem read_budget (d : ℕ) (t : Term) : (readTerm d t).cost ≤ 64*bitsOf t := by
  induction t with
  | const c => simp [readTerm,Aff.cost,bitsOf,termCode,List.length_append,natCode,intCode] <;> omega
  | var j => by_cases hj : j<d <;> simp [readTerm,hj,Aff.cost,bitsOf,termCode,natCode] <;> omega
  | add a b ha hb => simp only [readTerm,Aff.cost,add_bits]; omega
  | mul a b ha hb => simp only [readTerm,Aff.cost,mul_bits]; omega

private theorem whole_budget (f : Formula) (d h : ℕ) (dep : f.depth ≤ h) :
    (readFormula d f).cost ≤ (512*(formulaCode f).length)^(8^h) := by
  have pow1 (k x : ℕ) (hx : 0<x) : x ≤ x^(8^k) := by
    have hk : 1 ≤ 8^k := Nat.succ_le_of_lt (by positivity)
    simpa using Nat.pow_le_pow_right hx hk
  have merge (a b k : ℕ) : a^(k+1) + b^(k+1) ≤ (a+b)^(k+1) := by
    simpa only [pow_succ,Nat.mul_add] using Nat.add_le_add
      (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (show a≤a+b by omega) k))
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show b≤a+b by omega) k))
  have combine (a b k : ℕ) : a^(8^k)+b^(8^k) ≤ (a+b)^(8^k) := by
    have ek : 0 < 8^k := by positivity
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ek.ne'
    rw [hm]; exact merge a b m
  have budget_join (T X Y u v k : ℕ) (ht : 0<T) (hu : u ≤ (512*X)^(8^k))
      (hv : v ≤ (512*Y)^(8^k)) : u+v+32 ≤ (512*(T+X+Y))^(8^k) := by
    have tag := pow1 k (512*T) (by omega)
    calc
      u+v+32 ≤ ((512*X)^(8^k)+(512*Y)^(8^k))+(512*T)^(8^k) := by omega
      _ ≤ (512*X+512*Y)^(8^k)+(512*T)^(8^k) := Nat.add_le_add_right (combine _ _ k) _
      _ ≤ (512*X+512*Y+512*T)^(8^k) := combine _ _ k
      _ = _ := by congr 1; ring
  induction f generalizing h with
  | bot =>
    have hp := (tag_bits 0 (by decide)).1
    change 32 ≤ (512*(natCode 0).length)^(8^h)
    exact le_trans (by omega : 32 ≤ 512*(natCode 0).length) (pow1 _ _ (by omega))
  | eq a b | le a b =>
    have A := read_budget d a
    have B := read_budget d b
    have C := fixed_bits.2.2.1
    apply le_trans _ (pow1 _ _ (by simp [formulaCode,List.length_append,natCode]))
    simp only [readFormula,weak,Aff.cost,Matrix.cost,bitsOf,formulaCode,List.length_append] at *
    first | have := (tag_bits 1 (by decide)).1; omega | have := (tag_bits 2 (by decide)).1; omega
  | neg f ih =>
    have ht := (tag_bits 3 (by decide)).1
    have hv := ih h dep
    have add := combine (512*(formulaCode f).length) (512*(natCode 3).length) h
    have tag := pow1 h (512*(natCode 3).length) (by omega)
    change (readFormula d f).cost+32 ≤ _
    simp only [formulaCode,List.length_append]
    rw [Nat.mul_add,Nat.add_comm (512*(natCode 3).length)]
    omega
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth ≤ h at dep
    have A := ha h (le_trans (le_max_left _ _) dep)
    have B := hb h (le_trans (le_max_right _ _) dep)
    simp only [readFormula,Matrix.cost,formulaCode,List.length_append]
    first
    | simpa only [Nat.add_assoc] using budget_join _ _ _ _ _ h (tag_bits 4 (by decide)).1 A B
    | simpa only [Nat.add_assoc] using budget_join _ _ _ _ _ h (tag_bits 5 (by decide)).1 A B
  | ex j f ih =>
    change f.depth+1 ≤ h at dep
    cases h with
    | zero => omega
    | succ h =>
      have old := ih h (by omega)
      have st := (elim_budget (readFormula d f) (j-d)).trans (Nat.pow_le_pow_left old 8)
      change ((readFormula d f).elim (j-d)).cost ≤ _
      have le : 512*(formulaCode f).length ≤ 512*(formulaCode (.ex j f)).length := by
        simp only [formulaCode,List.length_append]; omega
      have atNext : ((readFormula d f).elim (j-d)).cost ≤
          (512*(formulaCode f).length)^(8^(h+1)) := by simpa only [← pow_mul,pow_succ 8 h] using st
      exact atNext.trans (Nat.pow_le_pow_left le _)

/-- Complete word bound for a quantifier-free branch. The comparisons, arithmetic
trees, rational numerators, denominators, and variable identifiers all contribute. -/
theorem frameMatrix_encoding_bound (s : List Z3) (j : ℕ) (hj : j ∈ List.range 48) :
    (formulaCode (frameMatrix s (j+1))).length ≤ (512*(formulaCode (sentence s)).length)^512 := by
  let q := j+1
  let f := allF (tests s q) id
  have hd := branch_depth_le s q (List.mem_range.mp hj)
  change ((List.range (pointStart q)).foldr Formula.ex f).depth ≤ _ at hd
  rw [(bound_measures _ _).2.2,List.length_range] at hd
  have core := whole_budget f (pointStart q) 3 (by omega)
  have init : (formulaCode f).length ≤ (formulaCode (sentence s)).length := branch_bits s j hj
  exact (Matrix.emit_bits _).trans (core.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ init) _))

theorem frameMatrix_polynomial_encoding :
    ∃ C : ℕ, ∀ (s : List Z3) (j : ℕ), j ∈ List.range 48 →
      (formulaCode (frameMatrix s (j+1))).length ≤ C*((voxelsCode s).length+1)^78336 := by
  obtain ⟨C,h⟩ := sentence_encoding_polynomial
  refine ⟨(512*C)^512,fun s j hj => ?_⟩
  have enc := (frameMatrix_encoding_bound s j hj).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 512 (h s)) 512)
  simpa only [← Nat.mul_assoc,mul_pow,← pow_mul] using enc

end IsohedralPolycube.Search.Projection
