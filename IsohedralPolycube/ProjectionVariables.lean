module

public import IsohedralPolycube.BoundedElimination

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection.RootTemplates

private theorem plugTerm_vars (ρ : ℕ → Term) (m : ℕ) (h : ∀ k, (ρ k).maxVar ≤ m) (a : Term) :
    (termPlug ρ a).maxVar ≤ m := by
  induction a <;> simp [termPlug, Term.maxVar, *]

private theorem plug_vars (ρ : ℕ → Term) (m : ℕ) (h : ∀ k, (ρ k).maxVar ≤ m) (a : Formula) :
    (plug ρ a).maxVar ≤ m := by
  induction a <;> simp [plug, Formula.maxVar, plugTerm_vars ρ m h, *]

private theorem integer_vars (i j : ℕ) (a : Term) : (atInteger i j a).maxVar ≤ a.maxVar := by
  induction a with
  | var k => by_cases e : k = i <;> simp [atInteger,termPlug,Term.maxVar,e]
  | const => exact le_rfl
  | add a b ha hb | mul a b ha hb => exact max_le_max ha hb

private theorem member_vars (f : Formula) (t : Term) (ht : t ∈ terms f) : t.maxVar ≤ f.maxVar := by
  induction f with
  | bot => simp [terms] at ht
  | eq a b | le a b =>
    obtain rfl : t = sub a b := by simpa [terms] using ht
    simp [sub,Term.maxVar,Formula.maxVar]
  | neg a ih => exact ih ht
  | ex i a ih => exact (ih ht).trans (le_max_right _ _)
  | conj a b ha hb | disj a b ha hb =>
    rcases List.mem_append.mp ht with h|h
    · exact (ha h).trans (le_max_left _ _)
    · exact (hb h).trans (le_max_right _ _)

private theorem site_vars {d : ℕ} (s : Site d) (i m : ℕ) (hp : s.p.maxVar ≤ m) (hq : s.q.maxVar ≤ m)
    (f : Formula) (hf : f.maxVar ≤ m) : (atSite s i f).maxVar ≤ m := by
  have atom (eq : Bool) (t : Term) (ht : t.maxVar ≤ m) : (atomAt s i eq t).maxVar ≤ m := by
    apply plug_vars
    intro k
    unfold slot
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · exact (integer_vars _ _ _).trans hp
    · exact (integer_vars _ _ _).trans hq
    · exact (integer_vars _ _ _).trans ht
    · exact Nat.zero_le _
  induction f with
  | bot | ex => exact Nat.zero_le _
  | eq a b | le a b => apply atom; simpa [sub,Term.maxVar,Formula.maxVar] using hf
  | neg a ih => exact ih hf
  | conj a b ha hb | disj a b ha hb => exact max_le (ha (le_of_max_le_left hf)) (hb (le_of_max_le_right hf))

theorem project_vars (d i : ℕ) (f : Formula) : (project d i f).maxVar ≤ f.maxVar := by
  have entry (s : Site d) (hs : s ∈ sites d f) : (atSite s i f).maxVar ≤ f.maxVar := by
    have bound (t : Term) (h : t = .const 0 ∨ t ∈ terms f) : t.maxVar ≤ f.maxVar := by
      rcases h with rfl|h
      · exact Nat.zero_le _
      · exact member_vars _ _ h
    obtain ⟨p,q⟩ := (site_mem f s).mp hs
    exact site_vars _ _ _ (bound _ p) (bound _ q) _ le_rfl
  have fold (l : List (Site d)) (h : ∀ x ∈ l, (atSite x i f).maxVar ≤ f.maxVar) :
      (anyF l (fun x => atSite x i f)).maxVar ≤ f.maxVar := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      exact max_le (h x (.head _)) (ih (fun y hy => h _ (.tail _ hy)))
  exact fold _ entry

theorem pass_vars (d : ℕ) (f : Formula) : (pass d f).maxVar ≤ f.maxVar := by
  induction f with
  | bot | eq | le => exact le_rfl
  | neg a ih => exact ih
  | conj a b ha hb | disj a b ha hb => exact max_le_max ha hb
  | ex i f ih =>
    by_cases e : f.depth = 0
    · simpa only [pass, ite_eq_left e, Formula.maxVar] using (project_vars d i f).trans (le_max_right i _)
    · simpa only [pass, ite_eq_right e, Formula.maxVar] using max_le_max_left i ih

end IsohedralPolycube.Search.Projection.RootTemplates
