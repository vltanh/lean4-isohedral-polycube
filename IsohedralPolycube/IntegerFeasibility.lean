module

public import IsohedralPolycube.FrameFeasibility

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection

/-! Exact expansion into integer-coefficient comparisons in the input format
for fixed-dimensional real feasibility. Store positive and negative terms
separately so evaluation at all ones bounds coefficient growth. -/
abbrev NatPoly (k : ℕ) := MvPolynomial (Fin k) ℕ

structure Expansion (k : ℕ) where
  plus : NatPoly k
  minus : NatPoly k
  den : ℕ

def Expansion.add (a b : Expansion k) : Expansion k :=
  ⟨a.plus * MvPolynomial.C b.den + b.plus * MvPolynomial.C a.den,
    a.minus * MvPolynomial.C b.den + b.minus * MvPolynomial.C a.den,a.den*b.den⟩

def Expansion.mul (a b : Expansion k) : Expansion k :=
  ⟨a.plus*b.plus+a.minus*b.minus,a.plus*b.minus+a.minus*b.plus,a.den*b.den⟩

def unfoldTerm (k : ℕ) : Term → Expansion k
  | .const c => ⟨MvPolynomial.C c.num.toNat,MvPolynomial.C (-c.num).toNat,c.den⟩
  | .var j => ⟨if h : j<k then MvPolynomial.X ⟨j,h⟩ else 0,0,1⟩
  | .add a b => (unfoldTerm k a).add (unfoldTerm k b)
  | .mul a b => (unfoldTerm k a).mul (unfoldTerm k b)

def positiveEval (v : Fin k → ℝ) (a : NatPoly k) :=
  MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) v a

def Expansion.numerator (v : Fin k → ℝ) (a : Expansion k) :=
  positiveEval v a.plus - positiveEval v a.minus

def pad (v : Fin k → ℝ) (j : ℕ) := if h : j<k then v ⟨j,h⟩ else 0

private theorem signed_nat (z : ℤ) : (z.toNat : ℝ) - ((-z).toNat : ℝ) = (z : ℝ) := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp <;> push_cast <;> ring

theorem unfoldTerm_correct (t : Term) (v : Fin k → ℝ) :
    0 < (unfoldTerm k t).den ∧
    (unfoldTerm k t).numerator v = ((unfoldTerm k t).den : ℝ)*t.val (pad v) := by
  induction t with
  | const c =>
    have hd : 0<c.den := Nat.pos_of_ne_zero c.den_nz
    refine ⟨hd,?_⟩
    have h := congrArg (fun q : ℚ => (q : ℝ)) c.num_div_den
    have hn : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_nz
    simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at h
    simp only [unfoldTerm, Expansion.numerator, positiveEval, MvPolynomial.eval₂Hom_C,
      Nat.coe_castRingHom, signed_nat, Term.val]
    field_simp [hn] at h
    nlinarith only [h]
  | var j =>
    by_cases h : j<k <;> simp [unfoldTerm,Expansion.numerator,positiveEval,Term.val,pad,h]
  | add a b ha hb =>
    refine ⟨Nat.mul_pos ha.1 hb.1,?_⟩
    have A := ha.2; have B := hb.2
    simp only [Expansion.numerator,positiveEval] at A B
    simp only [unfoldTerm,Expansion.add,Expansion.numerator,positiveEval,map_add,map_mul,
      MvPolynomial.eval₂Hom_C, Nat.coe_castRingHom, Nat.cast_mul, Term.val]
    linear_combination ((unfoldTerm k b).den : ℝ)*A + ((unfoldTerm k a).den : ℝ)*B
  | mul a b ha hb =>
    refine ⟨Nat.mul_pos ha.1 hb.1,?_⟩
    have A := ha.2; have B := hb.2
    simp only [unfoldTerm,Expansion.mul,Expansion.numerator,positiveEval,map_add,map_mul,
      Nat.cast_mul,Term.val]
    change _ = _
    calc _ = (unfoldTerm k a).numerator v * (unfoldTerm k b).numerator v := by
                unfold Expansion.numerator positiveEval; ring
         _ = _ := by rw [A,B]; ring

def Expansion.mass (a : Expansion k) : ℕ :=
  MvPolynomial.eval (fun _ => 1) a.plus + MvPolynomial.eval (fun _ => 1) a.minus + a.den

private theorem add_mass (a b : Expansion k) : (a.add b).mass ≤ a.mass*b.mass := by
  simp [Expansion.add,Expansion.mass]
  nlinarith

private theorem mul_mass (a b : Expansion k) : (a.mul b).mass ≤ a.mass*b.mass := by
  simp [Expansion.mul,Expansion.mass]
  nlinarith

/-- The common denominator and both coefficient sums have at most a linear
number of bits in the input term. No common-divisor normalization is required. -/
theorem expansion_mass_bound (k : ℕ) (t : Term) :
    (unfoldTerm k t).mass ≤ 2^(termCode t).length := by
  induction t with
  | const c =>
    have a := (bits_length_le_iff c.num.natAbs _).mp le_rfl
    have b := (bits_length_le_iff c.den _).mp le_rfl
    have e : c.num.toNat+(-c.num).toNat=c.num.natAbs := by cases c.num <;> simp
    have upperN : (bits c.num.natAbs).length ≤ (termCode (.const c)).length-1 := by
      rw [termCode_const_length]; omega
    have upperD : (bits c.den).length ≤ (termCode (.const c)).length-1 := by
      rw [termCode_const_length]; omega
    have u := Nat.pow_le_pow_right (by decide : 0<2) upperN
    have w := Nat.pow_le_pow_right (by decide : 0<2) upperD
    have len : (termCode (.const c)).length = ((termCode (.const c)).length-1)+1 := by
      rw [termCode_const_length]; omega
    simp only [unfoldTerm,Expansion.mass,MvPolynomial.eval_C,e]
    nth_rw 1 [len]
    rw [pow_succ]; omega
  | var j =>
    have len : 1 ≤ (termCode (.var j)).length := by simp [termCode]
    have hm := Nat.pow_le_pow_right (by decide : 0<2) len
    by_cases h : j<k <;> simp [unfoldTerm,Expansion.mass,h] <;> omega
  | add a b ha hb | mul a b ha hb =>
    have bound := Nat.mul_le_mul ha hb
    rw [← pow_add] at bound
    first
    | exact ((add_mass _ _).trans bound).trans (Nat.pow_le_pow_right (by decide) (by simp [termCode]; omega))
    | exact ((mul_mass _ _).trans bound).trans (Nat.pow_le_pow_right (by decide) (by simp [termCode]; omega))

private theorem deg_add (a b : NatPoly k) {M : ℕ} (ha : a.totalDegree ≤ M)
    (hb : b.totalDegree ≤ M) : (a+b).totalDegree ≤ M :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)

private theorem deg_mul (a b : NatPoly k) {M N : ℕ} (ha : a.totalDegree ≤ M)
    (hb : b.totalDegree ≤ N) : (a*b).totalDegree ≤ M+N :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

private theorem scale_degree (a : NatPoly k) (d : ℕ) : (a*MvPolynomial.C d).totalDegree ≤ a.totalDegree := by
  simpa only [MvPolynomial.totalDegree_C, Nat.add_zero] using
    MvPolynomial.totalDegree_mul a (MvPolynomial.C d)

theorem expansion_degree_bound (k : ℕ) (t : Term) :
    (unfoldTerm k t).plus.totalDegree ≤ t.degree ∧ (unfoldTerm k t).minus.totalDegree ≤ t.degree := by
  induction t with
  | const c =>
    change (MvPolynomial.C c.num.toNat : NatPoly k).totalDegree ≤ 0 ∧
      (MvPolynomial.C (-c.num).toNat : NatPoly k).totalDegree ≤ 0
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_C]
    exact ⟨le_rfl, le_rfl⟩
  | var j => by_cases h : j<k <;> simp [unfoldTerm,h,Term.degree]
  | add a b ha hb =>
    have L := le_max_left a.degree b.degree
    have R := le_max_right a.degree b.degree
    exact ⟨deg_add _ _ ((scale_degree _ _).trans (ha.1.trans L)) ((scale_degree _ _).trans (hb.1.trans R)),
      deg_add _ _ ((scale_degree _ _).trans (ha.2.trans L)) ((scale_degree _ _).trans (hb.2.trans R))⟩
  | mul a b ha hb =>
    exact ⟨deg_add _ _ (deg_mul _ _ ha.1 hb.1) (deg_mul _ _ ha.2 hb.2),
      deg_add _ _ (deg_mul _ _ ha.1 hb.2) (deg_mul _ _ ha.2 hb.1)⟩

private theorem term_degree_bits (t : Term) : t.degree ≤ (termCode t).length := by
  induction t <;> simp_all [Term.degree,termCode,List.length_append] <;> omega

private theorem coefficient_le_sum (p : NatPoly k) (e : Fin k →₀ ℕ) :
    p.coeff e ≤ MvPolynomial.eval (fun _ => 1) p := by
  classical
  rw [MvPolynomial.eval_eq']
  simp only [one_pow,Finset.prod_const_one,mul_one]
  by_cases h : e ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h
  · have eq : p.coeff e=0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [eq]

private theorem monomial_count (p : NatPoly k) (D : ℕ) (deg : p.totalDegree ≤ D) :
    p.support.card ≤ (D+1)^k := by
  classical
  let index (e : ↥p.support) (j : Fin k) : Fin (D+1) :=
    ⟨e.val j,Nat.lt_succ_of_le (((MvPolynomial.le_degreeOf_of_mem_support j e.property).trans
      (p.degreeOf_le_totalDegree j)).trans deg)⟩
  have inj : Function.Injective index := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective _ inj

/-- At fixed k, dense expansion uses polynomially many monomial slots and
linearly many bits per coefficient, even when there are repeated rational leaves. -/
theorem expansion_encoding_bounds (k : ℕ) (t : Term) :
    ∀ p ∈ [(unfoldTerm k t).plus,(unfoldTerm k t).minus],
      p.support.card ≤ ((termCode t).length+1)^k ∧
      ∀ e, (bits (p.coeff e)).length ≤ (termCode t).length+1 := by
  intro p hp
  have deg := expansion_degree_bound k t
  have mass := expansion_mass_bound k t
  change MvPolynomial.eval (fun _ => 1) (unfoldTerm k t).plus +
    MvPolynomial.eval (fun _ => 1) (unfoldTerm k t).minus + _ ≤ _ at mass
  have finish (q : NatPoly k) (d : q.totalDegree≤t.degree)
      (h : MvPolynomial.eval (fun _ => 1) q ≤ 2^(termCode t).length) :
      q.support.card ≤ ((termCode t).length+1)^k ∧
      ∀ e, (bits (q.coeff e)).length ≤ (termCode t).length+1 := by
    refine ⟨monomial_count q _ (d.trans (term_degree_bits t)),?_⟩
    intro e
    apply (bits_length_le_iff _ _).mpr
    have c := (coefficient_le_sum q e).trans h
    rw [pow_succ]
    have powPos : 0<2^(termCode t).length := by positivity
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact finish _ deg.1 (by omega)
  · exact finish _ deg.2 (by omega)

inductive IntegerMatrix (k : ℕ) where
  | bot
  | zero (p q : NatPoly k)
  | le (p q : NatPoly k)
  | neg (f : IntegerMatrix k)
  | conj (f g : IntegerMatrix k)
  | disj (f g : IntegerMatrix k)

def IntegerMatrix.Holds (v : Fin k → ℝ) : IntegerMatrix k → Prop
  | .bot => False
  | .zero a b => positiveEval v a = positiveEval v b
  | .le a b => positiveEval v a ≤ positiveEval v b
  | .neg f => ¬ f.Holds v
  | .conj f g => f.Holds v ∧ g.Holds v
  | .disj f g => f.Holds v ∨ g.Holds v

def integerMatrix (k : ℕ) : Formula → IntegerMatrix k
  | .bot | .ex _ _ => .bot
  | .eq a b => let e := unfoldTerm k (sub a b); .zero e.plus e.minus
  | .le a b => let e := unfoldTerm k (sub a b); .le e.plus e.minus
  | .neg f => .neg (integerMatrix k f)
  | .conj f g => .conj (integerMatrix k f) (integerMatrix k g)
  | .disj f g => .disj (integerMatrix k f) (integerMatrix k g)

theorem integerMatrix_correct (f : Formula) (hf : f.depth=0) (v : Fin k → ℝ) :
    (integerMatrix k f).Holds v ↔ f.TrueAt (pad v) := by
  induction f with
  | bot => rfl
  | eq a b | le a b =>
    let e := unfoldTerm k (sub a b)
    obtain ⟨hd,h⟩ := unfoldTerm_correct (sub a b) v
    have pos : 0 < (e.den : ℝ) := by exact_mod_cast hd
    change e.numerator v = (e.den : ℝ) * (sub a b).val (pad v) at h
    have val_sub : (sub a b).val (pad v) = a.val (pad v) - b.val (pad v) := by
      simp [sub, Term.val, sub_eq_add_neg]
    rw [val_sub] at h
    have id : positiveEval v e.plus - positiveEval v e.minus =
        (e.den : ℝ)*(a.val (pad v)-b.val (pad v)) := h
    first
    | change _ = _ ↔ _ = _
      rw [← sub_eq_zero, id, mul_eq_zero]
      simp [pos.ne', sub_eq_zero]
    | change _ ≤ _ ↔ _ ≤ _
      have hle : (e.den : ℝ) * (a.val (pad v) - b.val (pad v)) ≤ 0 ↔
          a.val (pad v) - b.val (pad v) ≤ 0 := by
        simpa only [mul_zero] using
          (mul_le_mul_iff_right₀ pos : (e.den : ℝ) * (a.val (pad v) - b.val (pad v)) ≤
            (e.den : ℝ) * 0 ↔ a.val (pad v) - b.val (pad v) ≤ 0)
      rw [← sub_nonpos, id, hle, sub_nonpos]
  | neg f ih => exact not_congr (ih hf)
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at hf
    first | exact and_congr (ha (by omega)) (hb (by omega)) | exact or_congr (ha (by omega)) (hb (by omega))
  | ex j f _ => simp [Formula.depth] at hf

theorem integer_feasibility_iff_isohedral (P : Polycube) (s : List Z3) (hs : s.Nodup) (hc : s.toFinset=P.cells) :
    (∃ v : Fin 594 → ℝ, (integerMatrix 594 (pooledMatrix s)).Holds v) ↔ HasIsohedralTiling (shape P.cells) := by
  apply Iff.trans _ (pooledMatrix_iff_isohedral P s hs hc)
  constructor
  · rintro ⟨v,h⟩
    exact ⟨pad v,fun k hk => by simp [pad,not_lt.mpr hk],
      (integerMatrix_correct _ (pooledMatrix_quantifier_free s) v).mp h⟩
  · rintro ⟨v,hv,h⟩
    let w : Fin 594 → ℝ := fun i => v i
    refine ⟨w,(integerMatrix_correct _ (pooledMatrix_quantifier_free s) w).mpr ?_⟩
    have e : pad w=v := by
      funext j
      by_cases hj : j<594
      · simp [pad,w,hj]
      · simp [pad,hj,hv j (by omega)]
    rwa [e]

end IsohedralPolycube.Search.Projection
