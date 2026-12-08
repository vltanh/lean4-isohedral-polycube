module

public import IsohedralPolycube.CoefficientSize
public import IsohedralPolycube.BinaryCompiler

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace IsohedralPolycube
open Search

/-! A uniform polynomial bound on the actual prefix encoding. The exponent
below is deliberately loose. It counts fixed template operations as well as
input-dependent list expansions, avoiding any unit-cost assumption for
rational leaves. -/

private def K : ℕ := 400001^3 + (48:ℕ).factorial + 100000000
private def budget (s : List Z3) := K * ((voxelsCode s).length+1)^3
private def Fits (M e c : ℕ) : Prop := c+32 ≤ M^e
private def TW M e (a : Term) := Fits M e (termCode a).length
private def FW M e (f : Formula) := Fits M e (formulaCode f).length
private abbrev VW M e (x : Vec) := ∀ j, TW M e (x j)
private abbrev MW M e (x : Mat) := ∀ i j, TW M e (x i j)

private theorem grow {M e d n} (hM : 2 ≤ M) (h : Fits M e n) (hd : e ≤ d) : Fits M d n :=
  h.trans (Nat.pow_le_pow_right (by omega) hd)

private theorem tagLen (i : ℕ) (hi : i ≤ 6) : (natCode i).length ≤ 7 := by
  have hb := (bits_length_le_iff i 3).2 (by norm_num; omega)
  simp [natCode]
  omega

private theorem width_self (n : ℕ) : (bits n).length ≤ n :=
  (bits_length_le_iff _ _).2 Nat.lt_two_pow_self

private theorem budget_bounds (s : List Z3) :
    10000000*((voxelsCode s).length+1)^2 ≤ budget s ∧
    (48:ℕ).factorial ≤ budget s ∧ (shifts (200000*s.length)).length ≤ budget s ∧
    s.length ≤ budget s := by
  let x := (voxelsCode s).length+1
  have hx : 0 < x := Nat.succ_pos _
  have n : s.length ≤ x := by have := voxel_count_le_bits s; dsimp [x]; omega
  have x1 : 1 ≤ x^3 := Nat.one_le_pow _ _ hx
  have x2 : x^2 ≤ x^3 := Nat.pow_le_pow_right hx (by decide)
  have one : x ≤ x^3 := by simpa using (Nat.pow_le_pow_right hx (show 1 ≤ 3 by decide))
  have k₁ : 10000000 ≤ K := by unfold K; omega
  have k₂ : (48:ℕ).factorial ≤ K := by unfold K; omega
  have k₃ : 400001^3 ≤ K := by unfold K; omega
  refine ⟨Nat.mul_le_mul k₁ x2, k₂.trans (Nat.le_mul_of_pos_right _ x1), ?_, ?_⟩
  · rw [shifts_length]
    have inner : 2*(200000*s.length)+1 ≤ 400001*x := by omega
    exact (Nat.pow_le_pow_left inner 3).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ k₃)
  · exact (n.trans one).trans (by
      change x^3 ≤ K*x^3
      simpa only [one_mul] using (Nat.mul_le_mul_right (x^3) (show 1 ≤ K by omega)))

private theorem large (s : List Z3) : 10000000 ≤ budget s := by
  exact (Nat.le_mul_of_pos_right 10000000
    (show 0 < ((voxelsCode s).length+1)^2 by positivity)).trans (budget_bounds s).1

private theorem binary {M e d a b tag} (hM : 2 ≤ M) (ha : Fits M e a)
    (hb : Fits M d b) (ht : tag ≤ 32) : Fits M (max e d+1) (tag+a+b) := by
  have a' := grow hM ha (le_max_left e d)
  have b' := grow hM hb (le_max_right e d)
  unfold Fits at *
  rw [pow_succ]
  calc
    _ ≤ M^(max e d)*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hM

private theorem unary {M e a tag} (hM : 2 ≤ M) (ha : Fits M e a) (ht : tag ≤ M^e) :
    Fits M (e+1) (tag+a) := by
  unfold Fits at *
  rw [pow_succ]
  exact (show tag+a+32 ≤ M^e*2 by omega).trans (Nat.mul_le_mul_left _ hM)

private theorem addW {M e d a b} (hM : 2 ≤ M) (ha : TW M e a) (hb : TW M d b) :
    TW M (max e d+1) (.add a b) := by
  have len : (termCode (.add a b)).length = 2 + (termCode a).length + (termCode b).length := by
    simp only [termCode, List.length_append, List.length_cons, List.length_nil]
  rw [TW, len]
  exact binary hM ha hb (by decide)

private theorem mulW {M e d a b} (hM : 2 ≤ M) (ha : TW M e a) (hb : TW M d b) :
    TW M (max e d+1) (.mul a b) := by
  have len : (termCode (.mul a b)).length = 2 + (termCode a).length + (termCode b).length := by
    simp only [termCode, List.length_append, List.length_cons, List.length_nil]
  rw [TW, len]
  exact binary hM ha hb (by decide)

private theorem eqW {M e d a b} (hM : 2 ≤ M) (ha : TW M e a) (hb : TW M d b) :
    FW M (max e d+1) (.eq a b) := by
  simpa only [FW, formulaCode, List.length_append, Nat.add_assoc] using
    binary hM ha hb ((tagLen 1 (by decide)).trans (by decide : 7 ≤ 32))

private theorem leW {M e d a b} (hM : 2 ≤ M) (ha : TW M e a) (hb : TW M d b) :
    FW M (max e d+1) (.le a b) := by
  simpa only [FW, formulaCode, List.length_append, Nat.add_assoc] using
    binary hM ha hb ((tagLen 2 (by decide)).trans (by decide : 7 ≤ 32))

private theorem conjW {M e d a b} (hM : 2 ≤ M) (ha : FW M e a) (hb : FW M d b) :
    FW M (max e d+1) (.conj a b) := by
  simpa only [FW, formulaCode, List.length_append, Nat.add_assoc] using
    binary hM ha hb ((tagLen 4 (by decide)).trans (by decide : 7 ≤ 32))

private theorem disjW {M e d a b} (hM : 2 ≤ M) (ha : FW M e a) (hb : FW M d b) :
    FW M (max e d+1) (.disj a b) := by
  simpa only [FW, formulaCode, List.length_append, Nat.add_assoc] using
    binary hM ha hb ((tagLen 5 (by decide)).trans (by decide : 7 ≤ 32))

private theorem padded {M e c} (h : Fits M e c) : 32 ≤ M^e := by unfold Fits at h; omega

private theorem negW {M e a} (hM : 2 ≤ M) (ha : FW M e a) : FW M (e+1) (.neg a) := by
  simpa only [FW, formulaCode, List.length_append, Nat.add_assoc] using
    unary hM ha ((tagLen 3 (by decide)).trans ((by decide : 7 ≤ 32).trans (padded ha)))

private theorem botW {M} (h : 64 ≤ M) : FW M 1 .bot := by
  have := tagLen 0 (by decide)
  change (natCode 0).length+32 ≤ M^1
  rw [pow_one]; omega

private theorem foldW {α} {M e : ℕ} (hM : 64 ≤ M)
    (xs : List α) (len : xs.length ≤ M) (p : α → Formula)
    (hp : ∀ x ∈ xs, FW M e (p x)) (op : Formula → Formula → Formula)
    (tag : Word) (tlen : tag.length ≤ 32)
    (hop : ∀ a b, (formulaCode (op a b)).length = tag.length+(formulaCode a).length+(formulaCode b).length)
    (f : Formula) (init : FW M e f) :
    FW M (e+2) (xs.foldr (fun x tail => op (p x) tail) f) := by
  have acc (ys : List α) (h : ∀ x ∈ ys, FW M e (p x)) :
      (formulaCode (ys.foldr (fun x tail => op (p x) tail) f)).length+32 ≤
        (ys.length+1)*M^e := by
    induction ys with
    | nil =>
      simp only [List.foldr_nil, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact init
    | cons a ys ih =>
      have a' := h a (by simp)
      have r := ih (fun z hz => h z (by simp [hz]))
      change (formulaCode (op (p a) _)).length+32 ≤ _
      rw [hop, List.length_cons, Nat.succ_mul]
      change (formulaCode (p a)).length+32 ≤ M^e at a'
      omega
  have last : xs.length+1 ≤ M*M := by nlinarith
  exact (acc xs hp).trans (by
    change (xs.length+1)*M^e ≤ M^(e+2)
    rw [pow_add, pow_two, mul_comm (M^e)]
    exact Nat.mul_le_mul_right _ last)

private theorem anyW {α M e} (hM : 64 ≤ M) (he : 1 ≤ e) (xs : List α)
    (len : xs.length ≤ M) (p : α → Formula) (h : ∀ x ∈ xs, FW M e (p x)) :
    FW M (e+2) (anyF xs p) :=
  foldW hM xs len p h Formula.disj (natCode 5) ((tagLen _ (by decide)).trans (by decide))
    (by intros; simp [formulaCode, Nat.add_assoc]) .bot (grow (by omega) (botW hM) he)

private theorem allW {α M e} (hM : 64 ≤ M) (he : 2 ≤ e) (xs : List α)
    (len : xs.length ≤ M) (p : α → Formula) (h : ∀ x ∈ xs, FW M e (p x)) :
    FW M (e+2) (allF xs p) :=
  foldW hM xs len p h Formula.conj (natCode 4) ((tagLen _ (by decide)).trans (by decide))
    (by intros; simp [formulaCode, Nat.add_assoc]) (.neg .bot) (grow (by omega) (negW (by omega) (botW hM)) he)

private theorem bindW {M e f} (hM : 2000 ≤ M) (he : 1 ≤ e) (xs : List ℕ)
    (len : xs.length ≤ M) (ids : ∀ i ∈ xs, i ≤ 596) (hf : FW M e f) :
    FW M (e+2) (xs.foldr Formula.ex f) := by
  have cost (ys : List ℕ) (hh : ∀ i ∈ ys, i ≤ 596) :
      (formulaCode (ys.foldr Formula.ex f)).length+32 ≤ (ys.length+1)*M^e := by
    induction ys with
    | nil =>
      simp only [List.foldr_nil, List.length_nil, Nat.zero_add, Nat.one_mul]
      exact hf
    | cons i ys ih =>
      have tail := ih (fun j hj => hh j (by simp [hj]))
      have hi := hh i (by simp)
      have wi := width_self i
      have tag := tagLen 6 (by decide)
      have wi' : (natCode i).length ≤ 1193 := by simp [natCode]; omega
      have exp : M ≤ M^e := by simpa using Nat.pow_le_pow_right (by omega : 0 < M) he
      simp only [List.foldr_cons, formulaCode, List.length_append, List.length_cons, Nat.succ_mul]
      simp only [Nat.succ_mul] at tail
      omega
  have step : xs.length+1 ≤ M*M := by nlinarith
  exact (cost xs ids).trans (by
    rw [pow_add, pow_two, mul_comm (M^e)]
    exact Nat.mul_le_mul_right _ step)

private theorem cap2 (s : List Z3) : 2 ≤ budget s := (by decide : 2 ≤ 10000000).trans (large s)
private theorem cap64 (s : List Z3) : 64 ≤ budget s := (by decide : 64 ≤ 10000000).trans (large s)

private theorem upT {s e d a} (h : TW (budget s) e a) (hd : e ≤ d) : TW (budget s) d a :=
  grow (cap2 s) h hd

private theorem upF {s e d f} (h : FW (budget s) e f) (hd : e ≤ d) : FW (budget s) d f :=
  grow (cap2 s) h hd

private theorem varW (s : List Z3) (i : ℕ) (h : i ≤ 596) : TW (budget s) 1 (.var i) := by
  have a := width_self i
  have m := large s
  simp [TW, Fits, termCode, natCode]
  omega

private theorem smallW (s : List Z3) (r : ℚ) (hn : r.num.natAbs ≤ 2) (hd : r.den ≤ 2) :
    TW (budget s) 1 (.const r) := by
  have a := width_self r.num.natAbs
  have b := width_self r.den
  have m := large s
  change (termCode (.const _)).length+32 ≤ (budget s)^1
  rw [termCode_const_length, pow_one]
  omega

private theorem intW (s : List Z3) (z : ℤ)
    (h : z.natAbs ≤ 4000000*((voxelsCode s).length+1)^2) : TW (budget s) 1 (.const (z : ℚ)) := by
  have w := width_self z.natAbs
  have b := (budget_bounds s).1
  have hx : 1 ≤ ((voxelsCode s).length+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change (termCode (.const _)).length+32 ≤ (budget s)^1
  rw [termCode_const_length, pow_one, Rat.num_intCast, Rat.den_intCast]
  have one := width_self 1
  omega

private theorem centerW {s z} (hz : z ∈ s) (j : Axis) :
    TW (budget s) 1 (.const (centroidCoordinate s j-(z j:ℚ))) := by
  have h := centered_coefficient_code_length s z hz j
  have m := (budget_bounds s).1
  have sq : (voxelsCode s).length+1 ≤ ((voxelsCode s).length+1)^2 := by
    nlinarith
  change (termCode (.const _)).length+32 ≤ (budget s)^1
  rw [pow_one]
  omega

private theorem formulaWidth {M e f} (h : FW M e f) : (formulaCode f).length + 32 ≤ M ^ e := h

attribute [local irreducible] budget TW FW

private theorem sumW {s e x} (h : VW (budget s) e x) : TW (budget s) (e+2) (sum3 x) := by
  exact upT (s := s) (addW (cap2 s) (h 0) (addW (cap2 s) (h 1) (h 2))) (by omega)

private theorem dotW {s e d x y} (hx : VW (budget s) e x) (hy : VW (budget s) d y) :
    TW (budget s) (max e d+3) (dot x y) :=
  sumW (s := s) (fun j => mulW (cap2 s) (hx j) (hy j))

private theorem actW {s e d A x} (hA : MW (budget s) e A) (hx : VW (budget s) d x) :
    VW (budget s) (max e d+3) (act A x) := fun k => dotW (s := s) (hA k) hx

private theorem subW {s e d x y} (hx : TW (budget s) e x) (hy : TW (budget s) d y) :
    TW (budget s) (max (max e d) 1+2) (sub x y) :=
  upT (s := s) (addW (cap2 s) hx (mulW (cap2 s) (smallW s (-1) (by decide) (by decide)) hy)) (by omega)

private theorem matW (s : List Z3) (k : ℕ) (hk : k+8 ≤ 596) : MW (budget s) 1 (matAt k) := by
  intro i j
  have a := i.isLt; have b := j.isLt
  exact varW s _ (by omega)

private theorem vecW (s : List Z3) (k : ℕ) (hk : k+2 ≤ 596) : VW (budget s) 1 (vecAt k) := by
  intro i
  have a := i.isLt
  exact varW s _ (by omega)

private theorem basisW (s : List Z3) : MW (budget s) 1 basisVars := matW s 0 (by decide)
private theorem invW (s : List Z3) : MW (budget s) 1 inverseVars := matW s 9 (by decide)
private theorem rotW (s : List Z3) {i : ℕ} (hi : i < 48) : MW (budget s) 1 (rotVars i) :=
  matW s _ (by omega)
private theorem offsetW (s : List Z3) {i : ℕ} (hi : i < 48) : VW (budget s) 1 (offsetVars i) :=
  vecW s _ (by omega)
private theorem pointW (s : List Z3) {q : ℕ} (hq : q ≤ 48) : VW (budget s) 1 (testPoint q) :=
  vecW s _ (by unfold pointStart; omega)

private theorem unplaceW {s i e x} (hi : i < 48) (hx : VW (budget s) e x) :
    VW (budget s) (max e 1+5) (unplace i x) := by
  intro k
  exact upT (s := s) (actW (s := s) (fun a b => rotW s hi b a)
    (fun a => subW (s := s) (hx a) (offsetW s hi a)) k) (by omega)

private theorem zeroW (s : List Z3) : VW (budget s) 1 (integerV 0) :=
  fun _ => smallW s 0 (by decide) (by decide)

private theorem shiftW (s : List Z3) {z : Z3} (hz : z ∈ shifts (200000*s.length)) :
    VW (budget s) 1 (integerV z) := by
  intro j
  have h := (mem_shifts _ _).mp hz j
  have absBound : (z j).natAbs ≤ 200000*s.length := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact h
  have n := voxel_count_le_bits s
  apply intW
  nlinarith

private theorem allAxes {s e f} (he : 2 ≤ e) (h : ∀ j : Axis, FW (budget s) e (f j)) :
    FW (budget s) (e+2) (allF axes f) :=
  allW (cap64 s) he axes (show 3 ≤ budget s from (by decide : 3 ≤ 64).trans (cap64 s)) f
    (fun j _ => h j)

private theorem vmemberW (s : List Z3) (o : Bool) (x : Vec)
    (hx : VW (budget s) 20 x) : FW (budget s) 30 (member s o x) := by
  unfold member
  refine anyW (cap64 s) (e := 28) (by decide) s (budget_bounds s).2.2.2 _ ?_
  intro z hz
  refine allAxes (s := s) (e := 26) (by decide) ?_
  intro j
  let y := Term.add (x j) (.const (centroidCoordinate s j-(z j:ℚ)))
  have hy : TW (budget s) 21 y := addW (cap2 s) (hx j) (centerW (s := s) hz j)
  have numHalf : (1 / 2 : ℚ).num = 1 :=
    Rat.num_div_eq_of_coprime (a := 1) (b := 2) (by decide) (by decide)
  have denHalf : (1 / 2 : ℚ).den = 2 := by
    apply Int.ofNat.inj
    exact Rat.den_div_eq_of_coprime (a := 1) (b := 2) (by decide) (by decide)
  have negHalf : (-1 / 2 : ℚ) = -(1 / 2) := by ring
  have hl := smallW s (-1 / 2) (by rw [negHalf, Rat.num_neg_eq_neg_num, numHalf]; decide)
    (by rw [negHalf, Rat.den_neg_eq_den, denHalf])
  have hr := smallW s (1 / 2) (by rw [numHalf]; decide) (by rw [denHalf])
  cases o with
  | false => exact upF (s := s) (conjW (cap2 s) (leW (cap2 s) hl hy) (leW (cap2 s) hy hr)) (by decide)
  | true => exact upF (s := s) (conjW (cap2 s) (negW (cap2 s) (leW (cap2 s) hy hl))
      (negW (cap2 s) (leW (cap2 s) hr hy))) (by decide)

private theorem tileW {s q i z} (hi : i < 48) (hq : q ≤ 48) (hz : VW (budget s) 1 (integerV z))
    (o : Bool) : FW (budget s) 30 (tileAt s i z o (testPoint q)) := by
  apply vmemberW
  intro k
  exact upT (s := s) (unplaceW (s := s) hi
    (fun j => subW (s := s) (pointW s hq j) (actW (s := s) (basisW s) hz j)) k) (by decide)

private theorem equivW {s a b e} (ha : FW (budget s) e a) (hb : FW (budget s) e b) :
    FW (budget s) (e+3) (iffF a b) :=
  upF (s := s) (conjW (cap2 s) (disjW (cap2 s) (negW (cap2 s) ha) hb)
    (disjW (cap2 s) (negW (cap2 s) hb) ha)) (by omega)

private theorem allPointW {s q f e} (hq : q ≤ 48) (hf : FW (budget s) e f) :
    FW (budget s) (e+4) (allPoint (pointStart q) f) := by
  apply negW (cap2 s)
  apply bindW (e := e+1) ((by decide : 2000 ≤ 10000000).trans (large s)) (by omega)
  · simp only [List.length_map,List.length_range]
    exact (by decide : 3 ≤ 64).trans (cap64 s)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    unfold pointStart
    omega
  · exact negW (cap2 s) hf

private theorem eqVecW {s e d x y} (hx : VW (budget s) e x) (hy : VW (budget s) d y) :
    FW (budget s) (max (max e d) 1+3) (eqV x y) := by
  apply allAxes (s := s) (e := max (max e d) 1+1) (by omega)
  intro j
  exact upF (s := s) (eqW (cap2 s) (hx j) (hy j)) (by omega)

private theorem indicatorW (s : List Z3) (i j : Axis) :
    TW (budget s) 1 (.const (if i=j then 1 else 0)) := by
  split <;> apply smallW <;> decide

private theorem eqIdW {s a b} (ha : MW (budget s) 1 a) (hb : MW (budget s) 1 b) :
    FW (budget s) 9 (eqId a b) := by
  unfold eqId
  refine allAxes (s := s) (e := 7) (by decide) (fun i => ?_)
  refine allAxes (s := s) (e := 5) (by decide) (fun j => ?_)
  have lhs : TW (budget s) 4 (dot (a i) (tr b j)) :=
    dotW (s := s) (e := 1) (d := 1) (x := a i) (y := tr b j) (ha i) (fun k => hb k j)
  exact eqW (cap2 s) lhs (indicatorW s i j)

private theorem frobW {s a} (ha : MW (budget s) 1 a) (r : ℚ) (h : TW (budget s) 1 (.const (r*r))) :
    FW (budget s) 7 (frobenius a r) := by
  have diag : VW (budget s) 4 (fun i => dot (a i) (a i)) := fun i =>
    dotW (s := s) (e := 1) (d := 1) (x := a i) (y := a i) (ha i) (ha i)
  have lhs : TW (budget s) 6 (sum3 (fun i => dot (a i) (a i))) :=
    sumW (s := s) (e := 4) (x := fun i => dot (a i) (a i)) diag
  exact leW (cap2 s) lhs h

private theorem detW (s : List Z3) : TW (budget s) 12 (det3 basisVars) := by
  let b := basisW s
  have minor (i j : Axis) := subW (s := s) (mulW (cap2 s) (b 1 i) (b 2 j))
    (mulW (cap2 s) (b 1 j) (b 2 i))
  exact upT (s := s) (addW (cap2 s) (subW (s := s) (mulW (cap2 s) (b 0 0) (minor 1 2))
    (mulW (cap2 s) (b 0 1) (minor 0 2))) (mulW (cap2 s) (b 0 2) (minor 0 1))) (by decide)

private theorem baseW (s : List Z3) : FW (budget s) 8 baseTest := by
  have z : VW (budget s) 1 zeroV := fun _ => smallW s 0 (by decide) (by decide)
  have move : FW (budget s) 4 (eqV (offsetVars 0) zeroV) :=
    eqVecW (s := s) (e := 1) (d := 1) (x := offsetVars 0) (y := zeroV)
      (offsetW s (i := 0) (by decide)) z
  have tab : FW (budget s) 6 (allF axes fun i => allF axes fun j =>
      .eq (rotVars 0 i j) (.const (if i = j then 1 else 0))) := by
    refine allAxes (s := s) (e := 4) (by decide) (fun i => allAxes (s := s) (e := 2) (by decide) (fun j => ?_))
    exact eqW (cap2 s) (rotW s (i := 0) (by decide) i j) (indicatorW s i j)
  exact upF (s := s) (conjW (cap2 s) move tab) (by decide)

private theorem normW (s : List Z3) (a : ℕ) (ha : a ≤ 2000) :
    TW (budget s) 1 (.const (((a:ℚ)*(s.length:ℚ))^2)) := by
  have n : s.length ≤ (voxelsCode s).length+1 := by have := voxel_count_le_bits s; omega
  have p : (a*s.length)^2 ≤ (2000*((voxelsCode s).length+1))^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul ha n) _
  have lim : (a * s.length) ^ 2 ≤ 4000000 * ((voxelsCode s).length + 1) ^ 2 :=
    p.trans_eq (by rw [mul_pow]; norm_num)
  have h := intW s (((a * s.length) ^ 2 : ℕ) : ℤ) (by simpa only [Int.natAbs_natCast] using lim)
  push_cast at h
  exact h

private theorem detCoeffW (s : List Z3) {q : ℕ} (hq : q ≤ 48) :
    TW (budget s) 1 (.const ((q:ℚ)*s.length)) ∧ TW (budget s) 1 (.const (-((q:ℚ)*s.length))) := by
  have n : s.length ≤ (voxelsCode s).length+1 := by have := voxel_count_le_bits s; omega
  have nn := Nat.mul_le_mul hq n
  have lim : q*s.length ≤ 4000000*((voxelsCode s).length+1)^2 := by nlinarith
  have p := intW s ((q * s.length : ℕ) : ℤ) (by simpa only [Int.natAbs_natCast] using lim)
  have m := intW s (-((q * s.length : ℕ) : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using lim)
  push_cast at p m
  exact ⟨p, m⟩

private theorem rigidW (s : List Z3) {i} (hi : i < 48) :
    FW (budget s) 10 (rigidTest s.length i) := by
  have orth : FW (budget s) 9 (eqId (tr (rotVars i)) (rotVars i)) :=
    eqIdW (s := s) (fun a b => rotW s hi b a) (rotW s hi)
  have square : TW (budget s) 4 (dot (offsetVars i) (offsetVars i)) :=
    dotW (s := s) (e := 1) (d := 1) (x := offsetVars i) (y := offsetVars i)
      (offsetW s hi) (offsetW s hi)
  exact conjW (cap2 s) orth (leW (cap2 s) square (normW s 2000 (by decide)))

private theorem cellW (s : List Z3) {q} (hq : q ≤ 48) :
    FW (budget s) 9 (cellTest (testPoint q)) := by
  unfold cellTest
  refine allAxes (s := s) (e := 7) (by decide) ?_
  intro j
  have z := smallW s 0 (by decide) (by decide)
  have one := smallW s 1 (by decide) (by decide)
  have t : TW (budget s) 4 (act inverseVars (testPoint q) j) :=
    actW (s := s) (e := 1) (d := 1) (A := inverseVars) (x := testPoint q)
      (invW s) (pointW s hq) j
  exact conjW (cap2 s) (leW (cap2 s) z t) (negW (cap2 s) (leW (cap2 s) one t))

private abbrev offsets (s : List Z3) := shifts (200000*s.length)

private theorem rangeLen (s : List Z3) {q} (hq : q ≤ 48) : (List.range q).length ≤ budget s := by
  rw [List.length_range]
  exact hq.trans ((by decide : 48 ≤ 64).trans (cap64 s))

private theorem coverW (s : List Z3) {q} (hq : q ≤ 48) : FW (budget s) 39 (coverTest s q (offsets s)) := by
  apply allPointW (s := s) hq
  apply disjW (d := 34) (cap2 s) (negW (cap2 s) (cellW s hq))
  apply anyW (cap64 s) (e := 32) (by decide) _ (rangeLen s hq)
  intro i hi
  apply anyW (cap64 s) (e := 30) (by decide) _ (budget_bounds s).2.2.1
  intro z hz
  exact tileW (s := s) ((List.mem_range.mp hi).trans_le hq) hq (shiftW s hz) false

private theorem packW (s : List Z3) {q} (hq : q ≤ 48) : FW (budget s) 42 (packTest s q (offsets s)) := by
  apply allW (cap64 s) (e := 40) (by decide) _ (rangeLen s hq); intro i hi
  apply allW (cap64 s) (e := 38) (by decide) _ (rangeLen s hq); intro j hj
  apply allW (cap64 s) (e := 36) (by decide) _ (budget_bounds s).2.2.1; intro z hz
  split
  · exact upF (s := s) (negW (cap2 s) (botW (cap64 s))) (by decide)
  · exact allPointW (s := s) hq (negW (cap2 s) (conjW (cap2 s)
      (tileW (s := s) ((List.mem_range.mp hi).trans_le hq) hq (zeroW s) true)
      (tileW (s := s) ((List.mem_range.mp hj).trans_le hq) hq (shiftW s hz) true)))

private theorem latticeW (s : List Z3) {q} (hq : q ≤ 48) : FW (budget s) 13 (latticeTest q (offsets s)) := by
  apply allW (cap64 s) (e := 11) (by decide) _ (rangeLen s hq); intro i hi
  apply allAxes (s := s) (e := 9) (by decide); intro j
  apply anyW (cap64 s) (e := 7) (by decide) _ (budget_bounds s).2.2.1; intro z hz
  exact eqVecW (s := s) (actW (s := s) (rotW s ((List.mem_range.mp hi).trans_le hq)) (fun k => basisW s k j))
    (actW (s := s) (basisW s) (shiftW s hz))

private theorem actionW (s : List Z3) {q} (hq : q ≤ 48) :
    FW (budget s) 45 (actionTest s q (offsets s)) := by
  apply allW (cap64 s) (e := 43) (by decide) _ (rangeLen s hq); intro i hi
  have np : (List.range q).permutations.length ≤ budget s := by
    rw [List.length_permutations, List.length_range]
    exact (Nat.factorial_le hq).trans (budget_bounds s).2.1
  apply anyW (cap64 s) (e := 41) (by decide) _ np; intro π _
  apply allW (cap64 s) (e := 39) (by decide) _ (rangeLen s hq); intro j hj
  dsimp only
  split
  · rename_i hk
    apply anyW (cap64 s) (e := 37) (by decide) _ (budget_bounds s).2.2.1; intro z hz
    apply allPointW (s := s) hq
    apply equivW (s := s) (e := 30)
    · apply vmemberW
      intro k
      exact upT (s := s) (unplaceW (s := s) ((List.mem_range.mp hj).trans_le hq)
        (unplaceW (s := s) ((List.mem_range.mp hi).trans_le hq) (pointW s hq)) k) (by decide)
    · exact tileW (s := s) (hk.trans_le hq) hq (shiftW s hz) false
  · exact upF (s := s) (botW (cap64 s)) (by decide)

private theorem branchW (s : List Z3) {q} (hq : q ≤ 48) : FW (budget s) 49 (branch s q) := by
  unfold branch
  apply bindW ((by decide : 2000 ≤ 10000000).trans (large s)) (e := 47) (by decide)
  · rw [List.length_range]
    have := large s
    unfold pointStart
    omega
  · intro i hi
    have := List.mem_range.mp hi
    unfold pointStart at *
    omega
  · apply allW (cap64 s) (e := 45) (by decide) (p := id)
    · change 9 ≤ budget s
      exact (by decide : 9 ≤ 64).trans (cap64 s)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h|h|h|h|h|h|h|h|h <;> subst f
      · exact upF (s := s) (eqIdW (s := s) (invW s) (basisW s)) (by decide)
      · have h := normW s 1000 (by decide)
        have cap : TW (budget s) 1 (.const ((1000*(s.length:ℚ))*(1000*s.length))) := by
          simpa only [pow_two, Nat.cast_ofNat] using h
        have small : TW (budget s) 1 (.const ((10:ℚ)*10)) := by
          have one : 1 ≤ ((voxelsCode s).length + 1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have h' := intW s (100:ℤ) (by norm_num; omega)
          convert h' using 1
          norm_num
        exact upF (s := s) (conjW (cap2 s) (frobW (s := s) (basisW s) _ cap) (frobW (s := s) (invW s) _ small)) (by decide)
      · obtain ⟨pos,neg⟩ := detCoeffW s hq
        exact upF (s := s) (disjW (cap2 s) (eqW (cap2 s) (detW s) pos) (eqW (cap2 s) (detW s) neg)) (by decide)
      · exact upF (s := s) (baseW s) (by decide)
      · refine upF (s := s) (allW (cap64 s) (e := 10) (by decide) _ (rangeLen s hq) _ ?_) (by decide)
        intro i hi
        exact rigidW s ((List.mem_range.mp hi).trans_le hq)
      · exact upF (s := s) (coverW s hq) (by decide)
      · exact upF (s := s) (packW s hq) (by decide)
      · exact upF (s := s) (latticeW s hq) (by decide)
      · exact actionW s hq

/-- Every connective, binder, identifier, signed numerator and denominator in
the *actual prefix code* is charged. The absolute constants are independent
of the voxel list and the bound holds without the polycube promise. -/
theorem sentence_encoding_polynomial :
    ∃ C : ℕ, ∀ s : List Z3, (formulaCode (sentence s)).length ≤
      C*((voxelsCode s).length+1)^153 := by
  refine ⟨K^51,?_⟩
  intro s
  have h : FW (budget s) 51 (sentence s) := by
    apply anyW (cap64 s) (e := 49) (by decide) _ (rangeLen s (by decide : 48 ≤ 48))
    intro j hj
    exact branchW s (List.mem_range.mp hj)
  have width := formulaWidth h
  simp only [budget, mul_pow, ← pow_mul] at width
  exact (Nat.le_add_right _ _).trans width

/-- The executable word compiler returns an output of polynomial binary size
on every encoded list. -/
theorem compileVoxelWord_output_bound :
    ∃ C : ℕ, ∀ (s : List Z3) (w : Word), compileVoxelWord (voxelsCode s) = some w →
      w.length ≤ C * ((voxelsCode s).length + 1)^153 := by
  obtain ⟨C, h⟩ := sentence_encoding_polynomial
  refine ⟨C, ?_⟩
  intro s w he
  rw [compileVoxelWord_correct] at he
  cases Option.some.inj he
  exact h s

end IsohedralPolycube

namespace IsohedralPolycube.PrefixWriter

/-- The serializer's executed transition count is polynomial in the original
voxel input length when its supplied tree is the actual search sentence. -/
theorem sentence_serializer_time :
    ∃ C : ℕ, ∀ s : List Z3, (serialize (Search.sentence s)).1 ≤
      C * ((voxelsCode s).length + 1)^153 := by
  obtain ⟨C, h⟩ := sentence_encoding_polynomial
  refine ⟨5 * C, fun s => ?_⟩
  calc
    _ ≤ 5 * (formulaCode (Search.sentence s)).length := serialize_time _
    _ ≤ 5 * (C * ((voxelsCode s).length + 1)^153) := Nat.mul_le_mul_left _ (h s)
    _ = _ := by ring

end IsohedralPolycube.PrefixWriter
