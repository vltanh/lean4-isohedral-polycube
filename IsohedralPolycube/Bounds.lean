module

public import IsohedralPolycube.Sentence

@[expose] public section

/-! Structural bounds on the actual first-order syntax, uniform over all voxel lists. -/
namespace IsohedralPolycube.Search

def Term.maxVar : Term → ℕ
  | .var i => i | .const _ => 0 | .add a b | .mul a b => max a.maxVar b.maxVar

def Formula.maxVar : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.maxVar b.maxVar
  | .neg a => a.maxVar | .conj a b | .disj a b => max a.maxVar b.maxVar
  | .ex i a => max i a.maxVar

def Term.degree : Term → ℕ
  | .var _ => 1 | .const _ => 0 | .add a b => max a.degree b.degree | .mul a b => a.degree+b.degree

def Formula.degree : Formula → ℕ
  | .bot => 0 | .eq a b | .le a b => max a.degree b.degree
  | .neg a | .ex _ a => a.degree | .conj a b | .disj a b => max a.degree b.degree

def Formula.depth : Formula → ℕ
  | .bot | .eq _ _ | .le _ _ => 0 | .neg a => a.depth
  | .conj a b | .disj a b => max a.depth b.depth | .ex _ a => a.depth+1

private def TB (d : ℕ) (x : Term) := x.maxVar ≤ 596 ∧ x.degree ≤ d
private def FB (h : ℕ) (f : Formula) := f.maxVar ≤ 596 ∧ f.degree ≤ 3 ∧ f.depth ≤ h
private def VB (d : ℕ) (x : Vec) := ∀ j, TB d (x j)
private def MB (d : ℕ) (A : Mat) := ∀ i j, TB d (A i j)

private theorem cOK (a : ℚ) (d : ℕ) : TB d (.const a) := ⟨by decide,Nat.zero_le _⟩
private theorem tMono {a d e} (h : TB d a) (hd : d ≤ e) : TB e a := ⟨h.1,h.2.trans hd⟩
private theorem vMono {v d e} (h : VB d v) (hd : d ≤ e) : VB e v := fun j => tMono (h j) hd
private theorem fMono {f h k} (hf : FB h f) (hk : h ≤ k) : FB k f := ⟨hf.1,hf.2.1,hf.2.2.trans hk⟩
private theorem plusOK {a b d} (ha : TB d a) (hb : TB d b) : TB d (.add a b) :=
  ⟨max_le ha.1 hb.1,max_le ha.2 hb.2⟩
private theorem timesOK {a b d e} (ha : TB d a) (hb : TB e b) : TB (d+e) (.mul a b) :=
  ⟨max_le ha.1 hb.1,Nat.add_le_add ha.2 hb.2⟩
private theorem subOK {a b d} (ha : TB d a) (hb : TB d b) : TB d (sub a b) := by
  exact plusOK ha (tMono (timesOK (cOK (-1) 0) hb) (by omega))
private theorem sumOK {u d} (h : VB d u) : TB d (sum3 u) := plusOK (h 0) (plusOK (h 1) (h 2))
private theorem dotOK {u v d e} (hu : VB d u) (hv : VB e v) : TB (d+e) (dot u v) :=
  sumOK (fun j => timesOK (hu j) (hv j))
private theorem subVOK {u v d} (hu : VB d u) (hv : VB d v) : VB d (subV u v) :=
  fun j => subOK (hu j) (hv j)
private theorem actOK {A v d e} (hA : MB d A) (hv : VB e v) : VB (d+e) (act A v) :=
  fun j => dotOK (hA j) hv
private theorem trOK {A d} (hA : MB d A) : MB d (tr A) := fun i j => hA j i
private theorem eqOK {a b d e} (ha : TB d a) (hb : TB e b) (hd : d ≤ 3) (he : e ≤ 3) : FB 0 (.eq a b) :=
  ⟨max_le ha.1 hb.1,max_le (ha.2.trans hd) (hb.2.trans he),Nat.le_refl _⟩
private theorem leOK {a b d e} (ha : TB d a) (hb : TB e b) (hd : d ≤ 3) (he : e ≤ 3) : FB 0 (.le a b) :=
  ⟨max_le ha.1 hb.1,max_le (ha.2.trans hd) (hb.2.trans he),Nat.le_refl _⟩
private theorem ltOK {a b d e} (ha : TB d a) (hb : TB e b) (hd : d ≤ 3) (he : e ≤ 3) : FB 0 (ltF a b) :=
  leOK hb ha he hd
private theorem botOK (h:ℕ) : FB h .bot := ⟨by decide,by decide,Nat.zero_le _⟩
private theorem negOK {f h} (hf : FB h f) : FB h (.neg f) := hf
private theorem andOK {f g h} (hf : FB h f) (hg : FB h g) : FB h (.conj f g) :=
  ⟨max_le hf.1 hg.1,max_le hf.2.1 hg.2.1,max_le hf.2.2 hg.2.2⟩
private theorem orOK {f g h} (hf : FB h f) (hg : FB h g) : FB h (.disj f g) :=
  ⟨max_le hf.1 hg.1,max_le hf.2.1 hg.2.1,max_le hf.2.2 hg.2.2⟩
private theorem impOK {f g h} (hf : FB h f) (hg : FB h g) : FB h (implies f g) := orOK (negOK hf) hg
private theorem iffOK {f g h} (hf : FB h f) (hg : FB h g) : FB h (iffF f g) :=
  andOK (impOK hf hg) (impOK hg hf)

private theorem mapAllOK {α} (xs : List α) {F : α → Formula} {h} (hp : ∀ t ∈ xs, FB h (F t)) : FB h (allF xs F) := by
  induction xs with
  | nil => exact negOK (botOK h)
  | cons a l ih => exact andOK (hp a (by simp)) (ih (fun t ht => hp t (by simp [ht])))
private theorem mapAnyOK {α} (xs : List α) {F : α → Formula} {h} (hp : ∀ t ∈ xs, FB h (F t)) : FB h (anyF xs F) := by
  induction xs with
  | nil => exact botOK h
  | cons a l ih => exact orOK (hp a (by simp)) (ih (fun t ht => hp t (by simp [ht])))

private theorem bindOK (xs : List ℕ) {h f} (hf : FB h f) (hv : ∀ j ∈ xs, j ≤ 596) :
    FB (h + xs.length) (xs.foldr Formula.ex f) := by
  induction xs with
  | nil => simpa using hf
  | cons j l ih =>
    have hr := ih (fun k hk => hv k (by simp [hk]))
    have hj := hv j (by simp)
    exact ⟨max_le hj hr.1,hr.2.1,by
      change (l.foldr Formula.ex f).depth + 1 ≤ h + (j::l).length
      simp only [List.length_cons]; omega⟩

private theorem pointOK {q f} (hq : q ≤ 48) (hf : FB 0 f) : FB 3 (allPoint (pointStart q) f) := by
  apply negOK
  have e := bindOK ((List.range 3).map (pointStart q+·)) (negOK hf) (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have h3 := List.mem_range.mp hj
    unfold pointStart; omega)
  simpa only [List.length_map,List.length_range,Nat.zero_add] using e

private theorem matOK (k : ℕ) (h : k+8 ≤ 596) : MB 1 (matAt k) := by
  intro i j
  have hi := i.isLt; have hj := j.isLt
  exact ⟨by change k+3*i.val+j.val ≤ 596; omega,by decide⟩
private theorem vecOK (k : ℕ) (h : k+2 ≤ 596) : VB 1 (vecAt k) := by
  intro j
  have hj := j.isLt
  exact ⟨by change k+j.val ≤ 596; omega,by decide⟩
private theorem invOK : MB 1 inverseVars := matOK 9 (by decide)
private theorem basisOK : MB 1 basisVars := matOK 0 (by decide)
private theorem rotOK {i : ℕ} (h : i < 48) : MB 1 (rotVars i) := matOK _ (by omega)
private theorem offsetOK {i : ℕ} (h : i < 48) : VB 1 (offsetVars i) := vecOK _ (by omega)
private theorem coordOK {q : ℕ} (h : q ≤ 48) : VB 1 (testPoint q) := vecOK _ (by unfold pointStart; omega)
private theorem zOK (z : Z3) : VB 0 (integerV z) := fun i => cOK _ _
private theorem undoOK {i v d} (hi : i < 48) (hv : VB d v) (hd : 1 ≤ d) : VB (1+d) (unplace i v) :=
  actOK (trOK (rotOK hi)) (subVOK hv (vMono (offsetOK hi) hd))

private theorem memberOK {s o x d} (hx : VB d x) (hd : d ≤ 3) : FB 0 (member s o x) := by
  unfold member
  apply mapAnyOK; intro z _
  apply mapAllOK; intro j _
  have hy (c : ℚ) : TB d (.add (x j) (.const c)) := plusOK (hx j) (cOK _ _)
  split
  · exact andOK (ltOK (cOK _ 0) (hy _) (by decide) hd) (ltOK (hy _) (cOK _ 0) hd (by decide))
  · exact andOK (leOK (cOK _ 0) (hy _) (by decide) hd) (leOK (hy _) (cOK _ 0) hd (by decide))

private theorem tileOK {s i q} (hi : i<48) (hq : q≤48) (z : Z3) (o : Bool) : FB 0 (tileAt s i z o (testPoint q)) := by
  apply memberOK (undoOK hi (subVOK (coordOK hq) (actOK basisOK (zOK z))) (by decide)) (by decide)

private theorem eqVOK {u v d e} (hu : VB d u) (hv : VB e v) (hd : d≤3) (he : e≤3) : FB 0 (eqV u v) :=
  mapAllOK _ (fun j _ => eqOK (hu j) (hv j) hd he)
private theorem eqIdOK {a b} (ha : MB 1 a) (hb : MB 1 b) : FB 0 (eqId a b) :=
  mapAllOK _ (fun i _ => mapAllOK _ (fun j _ => eqOK (dotOK (ha i) (trOK hb j)) (cOK _ 0) (by decide) (by decide)))
private theorem frobOK {a} (ha : MB 1 a) (r : ℚ) : FB 0 (frobenius a r) :=
  leOK (sumOK (fun j => dotOK (ha j) (ha j))) (cOK _ 0) (by decide) (by decide)
private theorem determinantOK {a} (ha : MB 1 a) : TB 3 (det3 a) := by
  have hm (i j : Axis) := subOK (timesOK (ha 1 i) (ha 2 j)) (timesOK (ha 1 j) (ha 2 i))
  exact plusOK (subOK (timesOK (ha 0 0) (hm 1 2)) (timesOK (ha 0 1) (hm 0 2)))
    (timesOK (ha 0 2) (hm 0 1))
private theorem detTestOK (size : ℚ) : FB 0 (detTest size) :=
  orOK (eqOK (determinantOK basisOK) (cOK _ 0) (by decide) (by decide))
    (eqOK (determinantOK basisOK) (cOK _ 0) (by decide) (by decide))
private theorem baseOK : FB 0 baseTest := andOK
  (eqVOK (offsetOK (i:=0) (by decide)) (fun _ => cOK _ 0) (by decide) (by decide))
  (mapAllOK _ (fun i _ => mapAllOK _ (fun j _ => eqOK (rotOK (i:=0) (by decide) i j) (cOK _ 0) (by decide) (by decide))))
private theorem rigidOK {n i} (hi : i<48) : FB 0 (rigidTest n i) :=
  andOK (eqIdOK (trOK (rotOK hi)) (rotOK hi))
    (leOK (dotOK (offsetOK hi) (offsetOK hi)) (cOK _ 0) (by decide) (by decide))
private theorem cellOK {q} (hq : q≤48) : FB 0 (cellTest (testPoint q)) := by
  apply mapAllOK; intro j _
  have x := actOK invOK (coordOK hq) j
  exact andOK (leOK (cOK _ 0) x (by decide) (by decide)) (ltOK x (cOK _ 0) (by decide) (by decide))

private theorem coverOK (s q sh) (hq : q≤48) : FB 3 (coverTest s q sh) := by
  apply pointOK hq
  apply impOK (cellOK hq)
  apply mapAnyOK; intro i hi; apply mapAnyOK; intro z _
  exact tileOK (lt_of_lt_of_le (List.mem_range.mp hi) hq) hq z false
private theorem packOK (s q sh) (hq : q≤48) : FB 3 (packTest s q sh) := by
  apply mapAllOK; intro i hi; apply mapAllOK; intro j hj; apply mapAllOK; intro z _
  split
  · exact negOK (botOK 3)
  · exact pointOK hq (negOK (andOK (tileOK (lt_of_lt_of_le (List.mem_range.mp hi) hq) hq 0 true)
      (tileOK (lt_of_lt_of_le (List.mem_range.mp hj) hq) hq z true)))
private theorem latticeOK (q sh) (hq : q≤48) : FB 0 (latticeTest q sh) := by
  apply mapAllOK; intro i hi; apply mapAllOK; intro k _; apply mapAnyOK; intro z _
  exact eqVOK (actOK (rotOK (lt_of_lt_of_le (List.mem_range.mp hi) hq)) (trOK basisOK k))
    (actOK basisOK (zOK z)) (by decide) (by decide)
private theorem actionOK (s q sh) (hq : q≤48) : FB 3 (actionTest s q sh) := by
  apply mapAllOK; intro i hi; apply mapAnyOK; intro π _; apply mapAllOK; intro j hj
  dsimp only
  split
  · rename_i hk
    apply mapAnyOK; intro z _; apply pointOK hq; apply iffOK
    · exact memberOK (undoOK (lt_of_lt_of_le (List.mem_range.mp hj) hq)
        (undoOK (lt_of_lt_of_le (List.mem_range.mp hi) hq) (coordOK hq) (by decide)) (by decide)) (by decide)
    · exact tileOK (lt_of_lt_of_le hk hq) hq z false
  · exact botOK 3

private theorem branchSharp (s q) (hq : q ≤ 48) :
    FB (3+(List.range (pointStart q)).length) (branch s q) := by
  unfold branch
  apply bindOK
  · apply mapAllOK; intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h|h <;> subst a <;> change FB 3 _
    · exact fMono (eqIdOK invOK basisOK) (by decide)
    · exact fMono (andOK (frobOK basisOK _) (frobOK invOK _)) (by decide)
    · exact fMono (detTestOK _) (by decide)
    · exact fMono baseOK (by decide)
    · apply fMono (h:=0) _ (by decide); apply mapAllOK; intro i hi
      exact rigidOK (lt_of_lt_of_le (List.mem_range.mp hi) hq)
    · exact coverOK _ _ _ hq
    · exact packOK _ _ _ hq
    · exact fMono (latticeOK _ _ hq) (by decide)
    · exact actionOK _ _ _ hq
  · intro k hk
    have := List.mem_range.mp hk
    unfold pointStart at *; omega

theorem branch_depth_le (s : List Z3) (q : ℕ) (hq : q ≤ 48) :
    (branch s q).depth ≤ 3 + pointStart q := by
  simpa using (branchSharp s q hq).2.2

private theorem branchOK (s q) (hq : q ≤ 48) : FB 597 (branch s q) :=
  fMono (branchSharp s q hq) (by simp only [List.length_range]; unfold pointStart; omega)

private theorem fold_dominates {α : Type*} (size : Formula → ℕ) (op : Formula → Formula → Formula)
    (h : ∀ f g, size (op f g) = max (size f) (size g)) (init : Formula) (p : α → Formula)
    (xs : List α) {x : α} (hx : x ∈ xs) :
    size (p x) ≤ size (xs.foldr (fun a f => op (p a) f) init) := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.foldr_cons,h]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem bound_measures (xs : List ℕ) (f : Formula) :
    f.maxVar ≤ (xs.foldr Formula.ex f).maxVar ∧
    (xs.foldr Formula.ex f).degree = f.degree ∧
    (xs.foldr Formula.ex f).depth = xs.length + f.depth := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    refine ⟨ih.1.trans (le_max_right _ _),ih.2.1,?_⟩
    change (xs.foldr Formula.ex f).depth + 1 = (a::xs).length + f.depth
    rw [ih.2.2,List.length_cons]
    omega

private theorem last_branch_lower (s : List Z3) :
    596 ≤ (branch s 48).maxVar ∧ 3 ≤ (branch s 48).degree ∧ 597 ≤ (branch s 48).depth := by
  let q : ℕ := 48
  let n := s.length
  let sh := shifts (200000*n)
  let tests := [eqId inverseVars basisVars, both (frobenius basisVars (1000*n)) (frobenius inverseVars 10),
    detTest (q*n), baseTest, allF (List.range q) (rigidTest n), coverTest s q sh,
    packTest s q sh, latticeTest q sh, actionTest s q sh]
  let outer := List.range (pointStart q)
  have hc : coverTest s q sh ∈ tests := by simp [tests]
  have hd : detTest (q*n) ∈ tests := by simp [tests]
  have cc : 596 ≤ (coverTest s q sh).maxVar := by
    change 596 ≤ max 594 (max 595 (max 596 _))
    omega
  have dc : 3 ≤ (coverTest s q sh).depth := by
    change 3 ≤ _ + 1 + 1 + 1
    omega
  have dg : (detTest (q*n)).degree = 3 := rfl
  have wc : (coverTest s q sh).maxVar ≤ (allF tests id).maxVar :=
    fold_dominates Formula.maxVar Formula.conj (fun _ _ => rfl) (.neg .bot) id tests hc
  have gc : (detTest (q*n)).degree ≤ (allF tests id).degree :=
    fold_dominates Formula.degree Formula.conj (fun _ _ => rfl) (.neg .bot) id tests hd
  have zc : (coverTest s q sh).depth ≤ (allF tests id).depth :=
    fold_dominates Formula.depth Formula.conj (fun _ _ => rfl) (.neg .bot) id tests hc
  have h := bound_measures outer (allF tests id)
  have len : outer.length = 594 := by simp [outer,pointStart,q]
  change 596 ≤ (outer.foldr Formula.ex (allF tests id)).maxVar ∧
    3 ≤ (outer.foldr Formula.ex (allF tests id)).degree ∧
    597 ≤ (outer.foldr Formula.ex (allF tests id)).depth
  refine ⟨cc.trans (wc.trans h.1),?_,?_⟩
  · rw [h.2.1,← dg]
    exact gc
  · rw [h.2.2,len]
    omega

/-- Every generated sentence has maximum variable identifier exactly 596, atomic
polynomial degree exactly three and quantifier nesting depth exactly 597.
The determinant attains the cubic bound; the last branch attains the other two. -/
theorem syntax_exact (s : List Z3) : (sentence s).maxVar = 596 ∧
    (sentence s).degree = 3 ∧ (sentence s).depth = 597 := by
  have upper : FB 597 (sentence s) := by
    apply mapAnyOK; intro j hj
    exact branchOK s (j+1) (by have := List.mem_range.mp hj; omega)
  have lower := last_branch_lower s
  have occurs : 47 ∈ List.range 48 := by decide
  have lift (size : Formula → ℕ) (h : ∀ f g, size (.disj f g) = max (size f) (size g)) :
      size (branch s 48) ≤ size (sentence s) :=
    fold_dominates size Formula.disj h .bot (fun j => branch s (j+1)) _ occurs
  exact ⟨le_antisymm upper.1 (lower.1.trans (lift Formula.maxVar (fun _ _ => rfl))),
    le_antisymm upper.2.1 (lower.2.1.trans (lift Formula.degree (fun _ _ => rfl))),
    le_antisymm upper.2.2 (lower.2.2.trans (lift Formula.depth (fun _ _ => rfl)))⟩

/-- The earlier coarse syntax estimate follows from the exact maxima. -/
theorem syntax_bounds (s : List Z3) : (sentence s).maxVar ≤ 596 ∧
    (sentence s).degree ≤ 10 ∧ (sentence s).depth ≤ 597 := by
  obtain ⟨v,d,h⟩ := syntax_exact s
  omega

theorem sentence_bounds (s : List Z3) : (sentence s).maxVar ≤ 596 ∧
    (sentence s).degree ≤ 3 ∧ (sentence s).depth ≤ 597 := by
  obtain ⟨v,d,h⟩ := syntax_exact s
  exact ⟨v.le,d.le,h.le⟩

end IsohedralPolycube.Search
