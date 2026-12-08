module

public import IsohedralPolycube.Sentence

@[expose] public section

/-! Projection along a coordinate in which the atoms are affine. Coefficients
are polynomial expressions in arbitrary real parameters. A squared slope clears
each root denominator, and a positivity test discards poles. -/
namespace IsohedralPolycube.Search.Projection

inductive Aff where
  | param (t : Term)
  | coord (j : ℕ)
  | add (a b : Aff)
  | scale (c : Term) (a : Aff)

noncomputable def Aff.value (p v : ℕ → ℝ) : Aff → ℝ
  | .param t => t.val p
  | .coord j => v j
  | .add a b => a.value p v + b.value p v
  | .scale c a => c.val p * a.value p v

def Aff.slope (i : ℕ) : Aff → Term
  | .param _ => .const 0
  | .coord j => .const (if j = i then 1 else 0)
  | .add a b => .add (a.slope i) (b.slope i)
  | .scale c a => .mul c (a.slope i)

def Aff.drop (i : ℕ) : Aff → Aff
  | .param t => .param t
  | .coord j => if j = i then .param (.const 0) else .coord j
  | .add a b => .add (a.drop i) (b.drop i)
  | .scale c a => .scale c (a.drop i)

theorem Aff.split (a : Aff) (i : ℕ) (p v : ℕ → ℝ) (x : ℝ) :
    a.value p (Function.update v i x) = (a.slope i).val p * x + (a.drop i).value p v := by
  induction a with
  | param t => simp [value, slope, drop, Term.val]
  | coord j => by_cases h : j=i <;> simp [value, slope, drop, Term.val, Function.update, h]
  | add a b ha hb => simp only [value, slope, drop, Term.val, ha, hb]; ring
  | scale c a ha => simp only [value, slope, drop, Term.val, ha]; ring

structure Fraction where
  num : Aff
  den : Term

def Fraction.Live (p : ℕ → ℝ) (s : Fraction) := 0 < s.den.val p

noncomputable def Fraction.value (p v : ℕ → ℝ) (s : Fraction) := s.num.value p v / s.den.val p

def root (i : ℕ) (a : Aff) : Fraction :=
  let c := a.slope i
  ⟨.scale (.mul (.const (-1)) c) (a.drop i), .mul c c⟩

private theorem root_live (h : (a.slope i).val p ≠ 0) : (root i a).Live p := by
  simpa [root, Fraction.Live, Term.val, sq] using sq_pos_of_ne_zero h

private theorem factor (a : Aff) (i : ℕ) (p v : ℕ → ℝ) (x : ℝ)
    (h : (a.slope i).val p ≠ 0) :
    a.value p (Function.update v i x) = (a.slope i).val p * (x - (root i a).value p v) := by
  rw [a.split]
  simp only [root, Fraction.value, Aff.value, Term.val, Rat.cast_neg, Rat.cast_one]
  field_simp [h]
  ring

inductive Matrix where
  | bot
  | le (a : Aff)
  | neg (a : Matrix)
  | conj (a b : Matrix)
  | disj (a b : Matrix)

def Matrix.Holds (p v : ℕ → ℝ) : Matrix → Prop
  | .bot => False
  | .le a => a.value p v ≤ 0
  | .neg a => ¬a.Holds p v
  | .conj a b => a.Holds p v ∧ b.Holds p v
  | .disj a b => a.Holds p v ∨ b.Holds p v

def Matrix.roots (i : ℕ) : Matrix → List Fraction
  | .bot => []
  | .le a => [root i a]
  | .neg a => a.roots i
  | .conj a b | .disj a b => a.roots i ++ b.roots i

def Matrix.substitute (i : ℕ) (s : Fraction) : Matrix → Matrix
  | .bot => .bot
  | .le a => .le (.add (.scale s.den (a.drop i)) (.scale (a.slope i) s.num))
  | .neg a => .neg (a.substitute i s)
  | .conj a b => .conj (a.substitute i s) (b.substitute i s)
  | .disj a b => .disj (a.substitute i s) (b.substitute i s)

theorem Matrix.substitute_correct (f : Matrix) (i : ℕ) (s : Fraction)
    (p v : ℕ → ℝ) (hs : s.Live p) :
    (f.substitute i s).Holds p v ↔ f.Holds p (Function.update v i (s.value p v)) := by
  induction f with
  | bot => rfl
  | le a =>
    change s.den.val p * (a.drop i).value p v + (a.slope i).val p * s.num.value p v ≤ 0 ↔
      a.value p (Function.update v i (s.value p v)) ≤ 0
    rw [a.split]
    have pos : 0 < s.den.val p := hs
    have clear : s.den.val p * ((a.slope i).val p * s.value p v + (a.drop i).value p v) =
        s.den.val p * (a.drop i).value p v + (a.slope i).val p * s.num.value p v := by
      unfold Fraction.value
      field_simp [pos.ne']
      ring
    rw [← clear]
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ (b := _) (c := 0) pos)
  | neg a ha => exact not_congr ha
  | conj a b ha hb => exact and_congr ha hb
  | disj a b ha hb => exact or_congr ha hb

private def SameCut (x y r : ℝ) := (x ≤ r ↔ y ≤ r) ∧ (r ≤ x ↔ r ≤ y)

private theorem Matrix.same_cut (f : Matrix) (i : ℕ) (p v : ℕ → ℝ) (x y : ℝ)
    (h : ∀ r ∈ f.roots i, r.Live p → SameCut x y (r.value p v)) :
    f.Holds p (Function.update v i x) ↔ f.Holds p (Function.update v i y) := by
  induction f with
  | bot => rfl
  | le a =>
    change a.value _ _ ≤ 0 ↔ a.value _ _ ≤ 0
    by_cases hc : (a.slope i).val p = 0
    · simp only [a.split i p v x,a.split i p v y,hc,zero_mul,zero_add]
    · have cut := h (root i a) (by simp [roots]) (root_live hc)
      rw [factor a i p v x hc,factor a i p v y hc]
      simp only [mul_nonpos_iff, sub_nonpos, sub_nonneg, cut.1, cut.2]
  | neg a ha => exact not_congr (ha h)
  | conj a b ha hb =>
    exact and_congr (ha (fun r hr => h r (List.mem_append_left _ hr)))
      (hb (fun r hr => h r (List.mem_append_right _ hr)))
  | disj a b ha hb =>
    exact or_congr (ha (fun r hr => h r (List.mem_append_left _ hr)))
      (hb (fun r hr => h r (List.mem_append_right _ hr)))

def origin : Fraction := ⟨.param (.const 0), .const 1⟩
def shift (a : Fraction) (k : ℚ) : Fraction :=
  ⟨.add a.num (.param (.mul (.const k) a.den)), a.den⟩
def mid (a b : Fraction) : Fraction :=
  ⟨.add (.scale b.den a.num) (.scale a.den b.num), .mul (.const 2) (.mul a.den b.den)⟩

private theorem shift_value (a : Fraction) (k : ℚ) (p v : ℕ → ℝ) (ha : a.Live p) :
    (shift a k).value p v = a.value p v + k := by
  have hn := ne_of_gt ha
  simp only [shift, Fraction.value, Aff.value, Term.val]
  field_simp [hn]

private theorem mid_value (a b : Fraction) (p v : ℕ → ℝ) (ha : a.Live p) (hb : b.Live p) :
    (mid a b).value p v = (a.value p v + b.value p v) / 2 := by
  have hn := ne_of_gt ha
  have hm := ne_of_gt hb
  simp only [mid, Fraction.value, Aff.value, Term.val]
  norm_num1
  field_simp [hn, hm]

def samples (rs : List Fraction) : List Fraction :=
  ((([origin] ++ rs) ++ rs.map (fun a => shift a (-1))) ++ rs.map (fun a => shift a 1)) ++
    rs.flatMap (fun a => rs.map (mid a))

private theorem exists_sample (rs : List Fraction) (p v : ℕ → ℝ) (x : ℝ) :
    ∃ s ∈ samples rs, s.Live p ∧ ∀ r ∈ rs, r.Live p → SameCut x (s.value p v) (r.value p v) := by
  classical
  by_cases hit : ∃ a ∈ rs, a.Live p ∧ x = a.value p v
  · obtain ⟨a,ha,live,hx⟩ := hit
    exact ⟨a,by simp [samples,ha],live,fun _ _ _ => by simp [SameCut,hx]⟩
  have distinct (r) (hr : r ∈ rs) (lr : r.Live p) : x ≠ r.value p v := fun e => hit ⟨r,hr,lr,e⟩
  let lows := rs.toFinset.filter (fun a => a.Live p ∧ a.value p v < x)
  let highs := rs.toFinset.filter (fun a => a.Live p ∧ x < a.value p v)
  have lo (r) : r ∈ lows ↔ r ∈ rs ∧ r.Live p ∧ r.value p v < x := by simp [lows]
  have hi (r) : r ∈ highs ↔ r ∈ rs ∧ r.Live p ∧ x < r.value p v := by simp [highs]
  by_cases hl : lows.Nonempty
  · obtain ⟨a,ha,largest⟩ := lows.exists_max_image (fun t => t.value p v) hl
    obtain ⟨ar,al,ax⟩ := (lo a).mp ha
    by_cases hh : highs.Nonempty
    · obtain ⟨b,hb,smallest⟩ := highs.exists_min_image (fun t => t.value p v) hh
      obtain ⟨br,bl,bx⟩ := (hi b).mp hb
      refine ⟨mid a b,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a,ar,List.mem_map.mpr ⟨b,br,rfl⟩⟩),?_,?_⟩
      · change 0 < (2:ℚ)*(a.den.val p * b.den.val p)
        exact mul_pos (by norm_num) (mul_pos al bl)
      · intro r hr lr
        rw [mid_value _ _ _ _ al bl]
        rcases lt_or_gt_of_ne (distinct r hr lr) with h|h
        · have e := smallest r ((hi r).mpr ⟨hr,lr,h⟩)
          unfold SameCut
          constructor <;> constructor <;> intro h' <;> linarith
        · have e := largest r ((lo r).mpr ⟨hr,lr,h⟩)
          unfold SameCut
          constructor <;> constructor <;> intro h' <;> linarith
    · have mem : shift a 1 ∈ rs.map (fun t => shift t 1) := List.mem_map.mpr ⟨a,ar,rfl⟩
      refine ⟨shift a 1,?_,al,?_⟩
      · exact List.mem_append_left _ (List.mem_append_right _ mem)
      · intro r hr lr
        have below : r.value p v < x := by
          rcases lt_or_gt_of_ne (distinct r hr lr) with h|h
          · exact False.elim (hh ⟨r,(hi r).mpr ⟨hr,lr,h⟩⟩)
          · exact h
        have e := largest r ((lo r).mpr ⟨hr,lr,below⟩)
        rw [shift_value _ _ _ _ al]
        unfold SameCut
        norm_num only [Rat.cast_one, Rat.cast_neg]
        constructor <;> constructor <;> intro h' <;> linarith
  · by_cases hh : highs.Nonempty
    · obtain ⟨b,hb,smallest⟩ := highs.exists_min_image (fun t => t.value p v) hh
      obtain ⟨br,bl,bx⟩ := (hi b).mp hb
      have mem : shift b (-1) ∈ rs.map (fun t => shift t (-1)) := List.mem_map.mpr ⟨b,br,rfl⟩
      refine ⟨shift b (-1),?_,bl,?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
      · intro r hr lr
        have above : x < r.value p v := by
          rcases lt_or_gt_of_ne (distinct r hr lr) with h|h
          · exact h
          · exact False.elim (hl ⟨r,(lo r).mpr ⟨hr,lr,h⟩⟩)
        have e := smallest r ((hi r).mpr ⟨hr,lr,above⟩)
        rw [shift_value _ _ _ _ bl]
        unfold SameCut
        norm_num only [Rat.cast_one, Rat.cast_neg]
        constructor <;> constructor <;> intro h' <;> linarith
    · refine ⟨origin,by simp [samples],by norm_num [origin,Fraction.Live,Term.val],?_⟩
      intro r hr lr
      rcases lt_or_gt_of_ne (distinct r hr lr) with h|h
      · exact False.elim (hh ⟨r,(hi r).mpr ⟨hr,lr,h⟩⟩)
      · exact False.elim (hl ⟨r,(lo r).mpr ⟨hr,lr,h⟩⟩)

def Matrix.guarded (f : Matrix) (i : ℕ) (s : Fraction) : Matrix :=
  .conj (.neg (.le (.param s.den))) (f.substitute i s)

def Matrix.elim (i : ℕ) (f : Matrix) : Matrix :=
  (samples (f.roots i)).foldr (fun s g => .disj (f.guarded i s) g) .bot

theorem Matrix.elim_correct (f : Matrix) (i : ℕ) (p v : ℕ → ℝ) :
    (f.elim i).Holds p v ↔ ∃ x : ℝ, f.Holds p (Function.update v i x) := by
  have fold (xs : List Fraction) :
      (xs.foldr (fun s g => Matrix.disj (f.guarded i s) g) .bot).Holds p v ↔
        ∃ s ∈ xs, s.Live p ∧ f.Holds p (Function.update v i (s.value p v)) := by
    induction xs with
    | nil => simp [Holds]
    | cons s xs ih =>
      have guard : (f.guarded i s).Holds p v ↔ s.Live p ∧
          f.Holds p (Function.update v i (s.value p v)) := by
        change (¬s.den.val p ≤ 0) ∧ _ ↔ _
        rw [not_le]
        exact and_congr_right (fun hs => f.substitute_correct i s p v hs)
      change (f.guarded i s).Holds p v ∨ _ ↔ _
      rw [guard,ih]
      constructor
      · rintro (hs | ⟨a,ha,h⟩)
        · exact ⟨s,by simp,hs⟩
        · exact ⟨a,List.mem_cons_of_mem _ ha,h⟩
      · rintro ⟨a,ha,h⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inl h
        · exact Or.inr ⟨a,ha,h⟩
  rw [elim,fold]
  constructor
  · rintro ⟨s,_,_,h⟩
    exact ⟨_,h⟩
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs,live,cuts⟩ := exists_sample (f.roots i) p v x
    exact ⟨s,hs,live,(f.same_cut i p v x _ cuts).mp hx⟩

end IsohedralPolycube.Search.Projection
