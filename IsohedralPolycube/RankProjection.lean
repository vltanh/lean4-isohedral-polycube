module

public import IsohedralPolycube.RootTemplates

@[expose] public section
noncomputable section
namespace IsohedralPolycube.Search.Projection.RootTemplates
open Polynomial Parametric

private theorem val_sub (a b : Term) (v : Env) : (sub a b).val v = a.val v - b.val v := by
  simp [sub, Term.val, sub_eq_add_neg]

def terms : Formula → List Term
  | .bot => []
  | .eq a b | .le a b => [sub a b]
  | .neg f | .ex _ f => terms f
  | .conj f g | .disj f g => terms f++terms g

def termPlug (ρ : ℕ → Term) : Term → Term
  | .var j => ρ j
  | .const c => .const c
  | .add a b => .add (termPlug ρ a) (termPlug ρ b)
  | .mul a b => .mul (termPlug ρ a) (termPlug ρ b)

def plug (ρ : ℕ → Term) : Formula → Formula
  | .bot | .ex _ _ => .bot
  | .eq a b => .eq (termPlug ρ a) (termPlug ρ b)
  | .le a b => .le (termPlug ρ a) (termPlug ρ b)
  | .neg f => .neg (plug ρ f)
  | .conj f g => .conj (plug ρ f) (plug ρ g)
  | .disj f g => .disj (plug ρ f) (plug ρ g)

theorem val_plug (ρ : ℕ → Term) (v : ℕ → ℝ) (a : Term) :
    (termPlug ρ a).val v=a.val (fun k => (ρ k).val v) := by induction a <;> simp [termPlug,Term.val, *]

theorem plug_true (ρ : ℕ → Term) (v : ℕ → ℝ) (f : Formula) (hf : f.depth=0) :
    (plug ρ f).TrueAt v ↔ f.TrueAt (fun k => (ρ k).val v) := by
  induction f with
  | bot => rfl
  | eq a b | le a b => simp [Formula.TrueAt,plug,val_plug]
  | neg _ ih => exact not_congr (ih hf)
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at hf
    first | exact and_congr (ha (by omega)) (hb (by omega)) | exact or_congr (ha (by omega)) (hb (by omega))
  | ex _ _ _ => simp [Formula.depth] at hf

theorem plug_free (ρ : ℕ → Term) (f : Formula) : (plug ρ f).depth=0 := by induction f <;> simp [plug,Formula.depth, *]

def atInteger (i j : ℕ) (t : Term) := termPlug (fun k => if k=i then .const (j:ℚ) else .var k) t

private theorem atInteger_val (i j : ℕ) (t : Term) (v : ℕ → ℝ) :
    (atInteger i j t).val v=(fiberTerm i v t).eval (j:ℝ) := by
  rw [eval_fiber,atInteger,val_plug]
  congr 1
  funext k
  by_cases h : k=i <;> simp [h,Function.update,Term.val]

private theorem fiber_degree (t : Term) (i : ℕ) (v : ℕ → ℝ) : (fiberTerm i v t).natDegree ≤ t.degree := by
  induction t with
  | const => simp [fiberTerm,Term.degree]
  | var j => by_cases h : i=j <;> simp [fiberTerm,Term.degree,h]
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)

def template (d a b : ℕ) (m : Mode) (eq : Bool) := Classical.choose (fixed_template d a b m eq)

private theorem template_spec (d a b : ℕ) (m : Mode) (eq : Bool) :
    (template d a b m eq).depth = 0 ∧ ∀ v : Env, (template d a b m eq).TrueAt v ↔
      AtomHolds eq ((model d 2 v).eval (m.point (selected (model d 0 v) a) (selected (model d 1 v) b))) :=
  Classical.choose_spec (fixed_template d a b m eq)

structure Site (d : ℕ) where
  mode : Mode
  p : Term
  q : Term
  a : Fin (d+1)
  b : Fin (d+1)

def slot (d i : ℕ) (p q r : Term) (k : ℕ) : Term :=
  if k<2 then .const 0 else
    let t := (k-2)/(d+1)
    let j := (k-2)%(d+1)
    if t=0 then atInteger i j p else if t=1 then atInteger i j q else
    if t=2 then atInteger i j r else .const 0

private theorem recover (d i : ℕ) (p q r : Term) (l : ℕ) (t : Term)
    (which : (l=0 ∧ t=p) ∨ (l=1 ∧ t=q) ∨ (l=2 ∧ t=r)) (deg : t.degree≤d) (v : ℕ → ℝ) :
    model d l (fun k => (slot d i p q r k).val v)=fiberTerm i v t := by
  apply Eq.symm
  unfold model
  apply Lagrange.eq_interpolate_of_eval_eq _
  · intro a _ b _ hab
    change (a : ℝ) = (b : ℝ) at hab
    exact_mod_cast hab
  · simp only [Finset.card_range]
    exact (degree_le_natDegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le ((fiber_degree t i v).trans deg))))
  · intro j hj
    have jlt := Finset.mem_range.mp hj
    have nm : (2+l*(d+1)+j)-2=l*(d+1)+j := by omega
    have dv : (l*(d+1)+j)/(d+1)=l := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt jlt,zero_add]
    have md : (l*(d+1)+j)%(d+1)=j := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt jlt]
    simp only [slot, ite_eq_right (show ¬2+l*(d+1)+j<2 by omega), nm, dv, md]
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [atInteger_val]

def Site.value (s : Site d) (i : ℕ) (v : ℕ → ℝ) :=
  s.mode.point (selected (fiberTerm i v s.p) s.a.val) (selected (fiberTerm i v s.q) s.b.val)

def atomAt (s : Site d) (i : ℕ) (eq : Bool) (t : Term) :=
  plug (slot d i s.p s.q t) (template d s.a.val s.b.val s.mode eq)

private theorem atom_spec (s : Site d) (i : ℕ) (v : ℕ → ℝ) (eq : Bool) (t : Term)
    (hp : s.p.degree≤d) (hq : s.q.degree≤d) (hr : t.degree≤d) :
    (atomAt s i eq t).TrueAt v ↔ AtomHolds eq (t.val (Function.update v i (s.value i v))) := by
  have h := template_spec d s.a.val s.b.val s.mode eq
  rw [atomAt,plug_true _ _ _ h.1,h.2,
    recover _ _ _ _ _ 0 s.p (Or.inl ⟨rfl,rfl⟩) hp,
    recover _ _ _ _ _ 1 s.q (Or.inr (Or.inl ⟨rfl,rfl⟩)) hq,
    recover _ _ _ _ _ 2 t (Or.inr (Or.inr ⟨rfl,rfl⟩)) hr,eval_fiber]
  rfl

def atSite (s : Site d) (i : ℕ) : Formula → Formula
  | .bot | .ex _ _ => .bot
  | .eq a b => atomAt s i true (sub a b)
  | .le a b => atomAt s i false (sub a b)
  | .neg f => .neg (atSite s i f)
  | .conj a b => .conj (atSite s i a) (atSite s i b)
  | .disj a b => .disj (atSite s i a) (atSite s i b)

theorem atSite_spec (s : Site d) (i : ℕ) (v : ℕ → ℝ) (f : Formula) (hf : f.depth=0)
    (df : f.degree≤d) (hp : s.p.degree≤d) (hq : s.q.degree≤d) :
    (atSite s i f).TrueAt v ↔ f.TrueAt (Function.update v i (s.value i v)) := by
  induction f with
  | bot => rfl
  | eq a b =>
    have small : (sub a b).degree ≤ d := by simpa [sub, Term.degree, Formula.degree] using df
    simpa [atSite, Formula.TrueAt, AtomHolds, val_sub, sub_eq_zero] using
      (atom_spec s i v true (sub a b) hp hq small)
  | le a b =>
    have small : (sub a b).degree ≤ d := by simpa [sub, Term.degree, Formula.degree] using df
    simpa [atSite, Formula.TrueAt, AtomHolds, val_sub] using
      (atom_spec s i v false (sub a b) hp hq small)
  | neg _ ih => exact not_congr (ih hf df)
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at hf
    change max a.degree b.degree≤d at df
    first | exact and_congr (ha (by omega) (le_of_max_le_left df)) (hb (by omega) (le_of_max_le_right df))
          | exact or_congr (ha (by omega) (le_of_max_le_left df)) (hb (by omega) (le_of_max_le_right df))
  | ex _ _ _ => simp [Formula.depth] at hf

def tags (d : ℕ) (f : Formula) : List (Term × Fin (d+1)) :=
  ((Term.const 0)::terms f).flatMap (fun t => (List.finRange (d+1)).map (t,·))

def modes : List Mode := [.zero,.atRoot,.left,.right,.midpoint]

def sites (d : ℕ) (f : Formula) : List (Site d) :=
  modes.flatMap (fun m => (tags d f).flatMap (fun p =>
    (tags d f).map (fun q => ⟨m,p.1,q.1,p.2,q.2⟩)))

theorem sites_length (d : ℕ) (f : Formula) :
    (sites d f).length=5*((terms f).length+1)^2*(d+1)^2 := by
  have sumlen {α β} (l : List α) (g : α → List β) (c : ℕ) (h : ∀ x,(g x).length=c) :
      (l.flatMap g).length=l.length*c := by
    induction l with
    | nil => simp
    | cons x l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
  have tg : (tags d f).length=((terms f).length+1)*(d+1) := by
    rw [tags,sumlen _ _ (d+1) (by simp)]; rfl
  rw [sites,sumlen _ _ ((tags d f).length*(tags d f).length) (fun _ =>
    sumlen _ _ _ (by simp)),tg]
  change 5*_=_
  ring

private theorem tag_mem {d : ℕ} {f : Formula} {t : Term} (a : Fin (d+1)) :
    (t,a)∈tags d f ↔ t=.const 0 ∨ t∈terms f := by simp [tags, eq_comm]

theorem site_mem {d : ℕ} (f : Formula) (s : Site d) :
    s∈sites d f ↔ (s.p=.const 0 ∨ s.p∈terms f) ∧ (s.q=.const 0 ∨ s.q∈terms f) := by
  cases s with
  | mk m p q a b =>
    have hm : m∈modes := by cases m <;> simp [modes]
    constructor
    · intro h
      obtain ⟨m', _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨p', a'⟩, hp, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨q', b'⟩, hq, e⟩ := List.mem_map.mp h
      cases e
      exact ⟨(tag_mem _).mp hp, (tag_mem _).mp hq⟩
    · rintro ⟨hp, hq⟩
      exact List.mem_flatMap.mpr ⟨m, hm, List.mem_flatMap.mpr
        ⟨(p, a), (tag_mem a).mpr hp, List.mem_map.mpr ⟨(q, b), (tag_mem b).mpr hq, rfl⟩⟩⟩

theorem degree_mem {t : Term} (f : Formula) (h : t∈terms f) : t.degree≤f.degree := by
  induction f with
  | bot => simp [terms] at h
  | eq a b | le a b => simp [terms] at h; subst t; simp [sub,Term.degree,Formula.degree]
  | neg _ ih | ex _ _ ih => exact ih h
  | conj a b ha hb | disj a b ha hb =>
    rcases List.mem_append.mp h with h|h
    · exact (ha h).trans (le_max_left _ _)
    · exact (hb h).trans (le_max_right _ _)

private theorem root_label (i : ℕ) (v : ℕ → ℝ) (f : Formula) (x : ℝ) (h : x∈fiberRoots i v f) :
    ∃ t∈terms f,x∈rootsOf (fiberTerm i v t) := by
  induction f with
  | bot => simp [fiberRoots] at h
  | eq a b | le a b =>
    exact ⟨sub a b, by simp [terms], by simpa [sub, fiberTerm, fiberRoots, sub_eq_add_neg] using h⟩
  | neg _ ih | ex _ _ ih => exact ih h
  | conj a b ha hb | disj a b ha hb =>
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨t,ht,hx⟩ := ha h; exact ⟨t,List.mem_append_left _ ht,hx⟩
    · obtain ⟨t,ht,hx⟩ := hb h; exact ⟨t,List.mem_append_right _ ht,hx⟩

theorem represents_samples (d i : ℕ) (f : Formula) (df : f.degree≤d) (v : ℕ → ℝ) (x : ℝ)
    (hx : x∈cellSamples (fiberRoots i v f)) : ∃ s∈sites d f,s.value i v=x := by
  let R := fiberRoots i v f
  have find (a : ℝ) (ha : a∈R) : ∃ (t : Term) (k : Fin (d+1)),t∈terms f ∧ selected (fiberTerm i v t) k=a := by
    obtain ⟨t,ht,hit⟩ := root_label i v f a ha
    have len := (rank_bound hit).trans_le ((fiber_degree t i v).trans ((degree_mem f ht).trans df))
    exact ⟨t,⟨below (fiberTerm i v t) a,by omega⟩,ht,select_rank hit⟩
  simp only [cellSamples,sampleWith,Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at hx
  rcases hx with ((((rfl|r)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨⟨a,b⟩,hab,rfl⟩)
  · exact ⟨⟨.zero,.const 0,.const 0,0,0⟩,(site_mem _ _).mpr ⟨Or.inl rfl,Or.inl rfl⟩,rfl⟩
  · obtain ⟨t,k,h,y⟩ := find x r
    exact ⟨⟨.atRoot,t,t,k,k⟩,(site_mem _ _).mpr ⟨Or.inr h,Or.inr h⟩,y⟩
  · obtain ⟨t,k,h,y⟩ := find a ha
    exact ⟨⟨.left,t,t,k,k⟩,(site_mem _ _).mpr ⟨Or.inr h,Or.inr h⟩,congrArg (·-1) y⟩
  · obtain ⟨t,k,h,y⟩ := find a ha
    exact ⟨⟨.right,t,t,k,k⟩,(site_mem _ _).mpr ⟨Or.inr h,Or.inr h⟩,congrArg (·+1) y⟩
  · obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨t,k,ht,ta⟩ := find a ha
    obtain ⟨u,l,hu,ub⟩ := find b hb
    exact ⟨⟨.midpoint,t,u,k,l⟩,(site_mem _ _).mpr ⟨Or.inr ht,Or.inr hu⟩,by simp [Site.value,Mode.point,ta,ub]⟩

def project (d i : ℕ) (f : Formula) : Formula := anyF (sites d f) (fun s => atSite s i f)

/-- Each of polynomially many candidate samples evaluates the *same* Boolean
tree. No sign table for all atoms is formed. -/
theorem project_correct (d i : ℕ) (f : Formula) (hf : f.depth=0) (df : f.degree≤d) (v : ℕ → ℝ) :
    (project d i f).TrueAt v ↔ ∃ x : ℝ,f.TrueAt (Function.update v i x) := by
  rw [project,anyF_spec]
  have small (t : Term) (ht : t=.const 0 ∨ t∈terms f) : t.degree≤d := by
    rcases ht with rfl|h; exact Nat.zero_le _; exact (degree_mem f h).trans df
  have atSample (s : Site d) (hs : s∈sites d f) :=
    atSite_spec s i v f hf df (small _ ((site_mem f s).mp hs).1) (small _ ((site_mem f s).mp hs).2)
  constructor
  · rintro ⟨s,hs,ok⟩; exact ⟨_,(atSample s hs).mp ok⟩
  · intro exist
    obtain ⟨x,hx,truth⟩ := (fiber_samples_iff f hf i v).mp exist
    obtain ⟨s,hs,eq⟩ := represents_samples d i f df v x hx
    exact ⟨s,hs,(atSample s hs).mpr (eq ▸ truth)⟩

end IsohedralPolycube.Search.Projection.RootTemplates
