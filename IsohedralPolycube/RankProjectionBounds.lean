module

public import IsohedralPolycube.RankProjection

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection.RootTemplates

abbrev TemplateIndex (d : ℕ) := Fin (d+1) × Fin (d+1) × Mode × Bool

def templateOf (d : ℕ) (x : TemplateIndex d) := template d x.1 x.2.1 x.2.2.1 x.2.2.2

def nextDegree (d : ℕ) := max d (d*(Finset.univ.sup fun x : TemplateIndex d => (templateOf d x).degree))

def cap (d : ℕ) : ℕ := 32+
  (Finset.univ.sup fun x : TemplateIndex d => (formulaCode (templateOf d x)).length)+
  (Finset.univ.sup fun x : Fin (d+1) => (termCode (.const (x.val:ℚ))).length)

theorem ge_cap (d : ℕ) : 32≤cap d := by unfold cap; omega

private theorem term_bits_pos (t : Term) : 0<(termCode t).length := by cases t <;> simp [termCode]

theorem formula_bits_pos (f : Formula) : 0<(formulaCode f).length := by
  have ncode (n : ℕ) : 0<(natCode n).length := by simp [natCode]
  cases f <;> simp only [formulaCode,List.length_append] <;> first | exact ncode _ | have := ncode 1; have := ncode 2; have := ncode 3; have := ncode 4; have := ncode 5; have := ncode 6; omega

private theorem bot_bits : (formulaCode .bot).length = 1 := by
  simp [formulaCode, natCode, bits]

private theorem zero_bits : (termCode (.const 0)).length ≤ 32 := by
  norm_num [termCode, intCode, natCode, bits]

private theorem sub_bits (a b : Term) :
    (termCode (sub a b)).length≤(termCode a).length+(termCode b).length+32 := by
  have c : (termCode (.const (-1))).length ≤ 24 := by
    norm_num [termCode, intCode, natCode, bits]
  change (termCode (.add a (.mul (.const (-1)) b))).length≤_
  simp only [termCode,List.length_append,List.length_cons,List.length_nil] at *; omega

theorem termPlug_bits (ρ : ℕ → Term) (M : ℕ) (hm : 1≤M)
    (hρ : ∀ j, (termCode (ρ j)).length≤M*(termCode (.var j)).length) (t : Term) :
    (termCode (termPlug ρ t)).length≤M*(termCode t).length := by
  induction t with
  | var j => exact hρ j
  | const q => exact Nat.le_mul_of_pos_left _ hm
  | add a b ha hb | mul a b ha hb =>
    simp only [termPlug,termCode,List.length_append,List.length_cons,List.length_nil,Nat.mul_add] at *
    omega

theorem plug_bits (ρ : ℕ → Term) (M : ℕ) (hm : 1≤M)
    (hρ : ∀ j, (termCode (ρ j)).length≤M*(termCode (.var j)).length) (f : Formula) :
    (formulaCode (plug ρ f)).length≤M*(formulaCode f).length := by
  induction f with
  | bot => exact Nat.le_mul_of_pos_left _ hm
  | ex i f _ =>
    change (formulaCode .bot).length≤_
    rw [bot_bits]
    exact Nat.mul_pos hm (formula_bits_pos (.ex i f))
  | eq a b | le a b =>
    have a' := termPlug_bits ρ M hm hρ a
    have b' := termPlug_bits ρ M hm hρ b
    have mul (n : ℕ) := Nat.le_mul_of_pos_left (natCode n).length hm
    simp only [plug,formulaCode,List.length_append,Nat.mul_add]
    first | omega | have := mul 1; have := mul 2; omega
  | neg a ih =>
    have h := Nat.le_mul_of_pos_left (natCode 3).length hm
    simp only [plug,formulaCode,List.length_append,Nat.mul_add]; omega
  | conj a b ha hb | disj a b ha hb =>
    have h4 := Nat.le_mul_of_pos_left (natCode 4).length hm
    have h5 := Nat.le_mul_of_pos_left (natCode 5).length hm
    simp only [plug,formulaCode,List.length_append,Nat.mul_add]; omega

theorem termPlug_degree (ρ : ℕ → Term) (M : ℕ) (hρ : ∀ j, (ρ j).degree≤M) (t : Term) :
    (termPlug ρ t).degree≤M*t.degree := by
  induction t with
  | var j => simpa [termPlug,Term.degree] using hρ j
  | const => simp [termPlug,Term.degree]
  | add a b ha hb =>
    change max _ _≤M*max _ _
    exact max_le (ha.trans (Nat.mul_le_mul_left M (le_max_left _ _))) (hb.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
  | mul a b ha hb => simpa only [termPlug,Term.degree,Nat.mul_add] using Nat.add_le_add ha hb

theorem plug_degree (ρ : ℕ → Term) (M : ℕ) (hρ : ∀ j, (ρ j).degree≤M) (f : Formula) :
    (plug ρ f).degree≤M*f.degree := by
  induction f with
  | bot | ex => exact Nat.zero_le _
  | neg _ ih => exact ih
  | eq a b | le a b =>
    exact max_le ((termPlug_degree _ M hρ a).trans (Nat.mul_le_mul_left M (le_max_left _ _)))
      ((termPlug_degree _ M hρ b).trans (Nat.mul_le_mul_left M (le_max_right _ _)))
  | conj a b ha hb | disj a b ha hb =>
    exact max_le (ha.trans (Nat.mul_le_mul_left M (le_max_left _ _))) (hb.trans (Nat.mul_le_mul_left M (le_max_right _ _)))

private theorem int_bits (d i j : ℕ) (hj : j≤d) (t : Term) :
    (termCode (atInteger i j t)).length≤cap d*(termCode t).length := by
  apply termPlug_bits _ _ (by have := ge_cap d; omega)
  intro k
  by_cases eq : k=i
  · rw [ite_eq_left eq]
    have b := Finset.le_sup (f := fun x : Fin (d+1) => (termCode (.const (x.val:ℚ))).length)
      (Finset.mem_univ (⟨j,by omega⟩ : Fin (d+1)))
    exact (b.trans (by unfold cap; omega)).trans (Nat.le_mul_of_pos_right _ (term_bits_pos _))
  · rw [ite_eq_right eq]; exact Nat.le_mul_of_pos_left _ (by have := ge_cap d; omega)

private theorem int_degree (i j : ℕ) (t : Term) : (atInteger i j t).degree≤t.degree := by
  simpa only [atInteger, one_mul] using termPlug_degree (fun k => if k=i then Term.const (j:ℚ) else .var k) 1
    (by intro k; split_ifs <;> simp [Term.degree]) t

private theorem term_mem_bits {t} (f : Formula) (h : t∈terms f) : (termCode t).length≤(formulaCode f).length+32 := by
  induction f with
  | bot => simp [terms] at h
  | eq a b | le a b =>
    simp [terms] at h
    subst t
    have bnd := sub_bits a b
    simp only [formulaCode,List.length_append]; omega
  | neg a ih | ex _ a ih => have s := ih h; simp only [formulaCode,List.length_append]; omega
  | conj a b ha hb | disj a b ha hb =>
    rcases List.mem_append.mp h with h|h
    · have s := ha h; simp only [formulaCode,List.length_append]; omega
    · have s := hb h; simp only [formulaCode,List.length_append]; omega

private theorem terms_count (f : Formula) : (terms f).length≤(formulaCode f).length := by
  have tag (j : ℕ) : 0<(natCode j).length := by simp [natCode]
  have h₁ := tag 1
  have h₂ := tag 2
  induction f <;> simp only [terms,formulaCode,List.length_cons,List.length_nil,List.length_append] at * <;> omega

private theorem slot_bounds (d i : ℕ) (p q r : Term) (N : ℕ) (n : 1≤N)
    (bud : ∀ t∈[p,q,r], (termCode t).length≤N ∧ t.degree≤d) (k : ℕ) :
    (termCode (slot d i p q r k)).length≤cap d*N ∧ (slot d i p q r k).degree≤d := by
  have cz := ge_cap d
  have fixed := Nat.le_mul_of_pos_right (cap d) n
  have forTerm (t : Term) (h : t∈[p,q,r]) : ∀ j≤d, (termCode (atInteger i j t)).length≤cap d*N ∧ (atInteger i j t).degree≤d :=
    fun j hj => ⟨(int_bits d i j hj t).trans (Nat.mul_le_mul_left _ (bud t h).1),(int_degree _ _ _).trans (bud t h).2⟩
  unfold slot
  dsimp only
  have hj : (k - 2) % (d + 1) ≤ d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  split_ifs
  · exact ⟨zero_bits.trans (cz.trans fixed), Nat.zero_le _⟩
  · exact forTerm p (by simp) _ hj
  · exact forTerm q (by simp) _ hj
  · exact forTerm r (by simp) _ hj
  · exact ⟨zero_bits.trans (cz.trans fixed), Nat.zero_le _⟩

private theorem atom_bounds {d i : ℕ} (s : Site d) (eq : Bool) (t : Term) (N : ℕ) (n : 1≤N)
    (bud : ∀ z∈[s.p,s.q,t], (termCode z).length≤N ∧ z.degree≤d) :
    (formulaCode (atomAt s i eq t)).length≤(cap d)^2*N ∧ (atomAt s i eq t).degree≤nextDegree d := by
  let ρ := slot d i s.p s.q t
  let f := template d s.a.val s.b.val s.mode eq
  have slotSize (k : ℕ) := slot_bounds d i s.p s.q t N n bud k
  have M : 1≤cap d*N := Nat.mul_pos (by have := ge_cap d; omega) n
  have l := plug_bits ρ (cap d*N) M (fun k => (slotSize k).1.trans
    (Nat.le_mul_of_pos_right _ (term_bits_pos _))) f
  let x : TemplateIndex d := (s.a,s.b,s.mode,eq)
  have len := Finset.le_sup (f := fun x : TemplateIndex d => (formulaCode (templateOf d x)).length) (Finset.mem_univ x)
  have small : (formulaCode f).length≤cap d := len.trans (by unfold cap; omega)
  have degree := Finset.le_sup (f := fun x : TemplateIndex d => (templateOf d x).degree) (Finset.mem_univ x)
  exact ⟨l.trans ((Nat.mul_le_mul_left _ small).trans (le_of_eq (by ring))),
    (plug_degree ρ d (fun k => (slotSize k).2) f).trans ((Nat.mul_le_mul_left d degree).trans (le_max_right _ _))⟩

private theorem per_site {d i : ℕ} (s : Site d) (f : Formula) (N : ℕ) (n : 1≤N)
    (bud : ∀ t∈s.p::s.q::terms f, (termCode t).length≤N ∧ t.degree≤d) :
    (formulaCode (atSite s i f)).length≤cap d^2*N*(formulaCode f).length ∧
    (atSite s i f).degree≤nextDegree d ∧ (atSite s i f).depth=0 := by
  have m : 1≤cap d^2*N := Nat.mul_pos (pow_pos (by have := ge_cap d; omega) _) n
  induction f with
  | bot =>
    exact ⟨Nat.le_mul_of_pos_left _ m, Nat.zero_le _, rfl⟩
  | ex j f _ =>
    exact ⟨by change (formulaCode .bot).length ≤ _; rw [bot_bits]
              exact Nat.mul_pos m (formula_bits_pos (.ex j f)),
      Nat.zero_le _,rfl⟩
  | eq a b | le a b =>
    have both (flag : Bool) := atom_bounds (i:=i) s flag (sub a b) N n bud
    exact ⟨(both _).1.trans (Nat.le_mul_of_pos_right _ (formula_bits_pos _)),(both _).2,plug_free _ _⟩
  | neg a ih =>
    obtain ⟨l,h,w⟩ := ih bud
    have k := Nat.le_mul_of_pos_left (natCode 3).length m
    exact ⟨by simp only [atSite,formulaCode,List.length_append,Nat.mul_add]; omega,h,w⟩
  | conj a b ha hb | disj a b ha hb =>
    have side (t) (ht : t∈s.p::s.q::terms a) := bud t (by simpa only [terms,List.mem_cons,List.mem_append] using
      (show t=s.p ∨ t=s.q ∨ t∈terms a ∨ t∈terms b by simp only [List.mem_cons] at ht; tauto))
    have other (t) (ht : t∈s.p::s.q::terms b) := bud t (by simp only [terms,List.mem_cons,List.mem_append] at *; tauto)
    obtain ⟨la,da,wa⟩ := ha side
    obtain ⟨lb,db,wb⟩ := hb other
    have h4 := Nat.le_mul_of_pos_left (natCode 4).length m
    have h5 := Nat.le_mul_of_pos_left (natCode 5).length m
    exact ⟨by simp only [atSite,formulaCode,List.length_append,Nat.mul_add]; omega,max_le da db,by simp [atSite,Formula.depth,wa,wb]⟩

/-- Uniform bounds on the emitted binary word, transformed degree, and syntax. -/
theorem project_bounds (d i : ℕ) (f : Formula) (df : f.degree≤d) :
    let L := (formulaCode f).length
    (formulaCode (project d i f)).length ≤ (256*(d+1)^2*(cap d)^2)*(L+1)^4 ∧
    (project d i f).degree≤nextDegree d ∧ (project d i f).depth=0 := by
  let L := (formulaCode f).length
  let N := L+32
  let B := cap d^2*N*L
  have source (t : Term) (h : t=.const 0 ∨ t∈terms f) : (termCode t).length≤N ∧ t.degree≤d := by
    rcases h with rfl|h
    · exact ⟨zero_bits.trans (by dsimp [N]; omega), Nat.zero_le _⟩
    · exact ⟨term_mem_bits f h,(degree_mem f h).trans df⟩
  have H (s) (hs : s∈sites d f) := per_site (i:=i) s f N (by dsimp [N]; omega) (by
    intro t ht
    obtain ⟨p,q⟩ := (site_mem f s).mp hs
    rcases List.mem_cons.mp ht with rfl|ht
    · exact source _ p
    rcases List.mem_cons.mp ht with rfl|ht
    · exact source _ q
    · exact source _ (Or.inr ht))
  have fold (xs : List (Site d)) (mem : ∀ s∈xs,s∈sites d f) :
      (formulaCode (anyF xs (fun s => atSite s i f))).length≤xs.length*(B+16)+1 ∧
      (anyF xs (fun s => atSite s i f)).degree≤nextDegree d ∧ (anyF xs (fun s => atSite s i f)).depth=0 := by
    induction xs with
    | nil =>
      change (formulaCode Formula.bot).length≤0*(B+16)+1 ∧ _
      exact ⟨by rw [Nat.zero_mul, Nat.zero_add, bot_bits], Nat.zero_le _, rfl⟩
    | cons s xs ih =>
      obtain ⟨a,b,c⟩ := H s (mem s (by simp))
      obtain ⟨l,h,w⟩ := ih (fun t ht => mem t (by simp [ht]))
      have tag : (natCode 5).length ≤ 16 := by norm_num [natCode, bits]
      refine ⟨?_, max_le b h, ?_⟩
      · change (natCode 5 ++ formulaCode (atSite s i f) ++
          formulaCode (anyF xs (fun t => atSite t i f))).length ≤ _
        simp only [List.length_append, List.length_cons, Nat.succ_mul]
        change _ ≤ B at a
        omega
      · change max (atSite s i f).depth (anyF xs (fun t => atSite t i f)).depth = 0
        rw [c, w]
        rfl
  obtain ⟨bit,deg,depth⟩ := fold _ (fun _ h => h)
  refine ⟨bit.trans ?_,deg,depth⟩
  have size : (sites d f).length≤5*(L+1)^2*(d+1)^2 := by
    rw [sites_length]; gcongr; exact terms_count f
  have cpos : 0 < cap d := lt_of_lt_of_le (by decide : 0 < 32) (ge_cap d)
  have single : B+16≤40*(cap d)^2*(L+1)^2 := by
    have small : (L + 32) * L + 16 ≤ 40 * (L + 1) ^ 2 := by nlinarith
    calc
      B + 16 ≤ cap d ^ 2 * ((L + 32) * L + 16) := by
        dsimp only [B, N]
        nlinarith only [Nat.le_mul_of_pos_left 16 (pow_pos cpos 2)]
      _ ≤ cap d ^ 2 * (40 * (L + 1) ^ 2) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  calc
    _ ≤ (5*(L+1)^2*(d+1)^2)*(40*(cap d)^2*(L+1)^2)+1 := by gcongr
    _ ≤ (256*(d+1)^2*(cap d)^2)*(L+1)^4 := by
      have pos : 0 < (d + 1) ^ 2 * (cap d) ^ 2 * (L + 1) ^ 4 := by positivity
      nlinarith only [pos]

end IsohedralPolycube.Search.Projection.RootTemplates
