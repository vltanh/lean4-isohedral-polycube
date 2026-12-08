module
public import IsohedralPolycube.PhysicalTerms
@[expose] public section
namespace IsohedralPolycube.PositionValues
open ObservedFields PhysicalSource PhysicalTerms TemplateProgram TemplateSyntax BlockLoops Search

theorem any_apply {A} (p : A → Bool) (xs : List A) : (PhysicalTerms.any p).apply xs = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (p a || (PhysicalTerms.any p).apply xs) = _; rw [ih,List.any_cons]

theorem picked_mark {A} (p : A → Bool) (l : List A) (a : A) (r : List A) :
    (picked p).apply (mark l a r) = p a := by
  have no (w : List A) : (w.any fun _ => false) = false :=
    List.any_eq_false.mpr (by simp)
  simp [picked, any_apply, mark, List.any_append, List.any_map, Function.comp_def, no]

def selections {A B} (p : A → Bool) (f : List A → A → List A → B) (l : List A) : List A → List B
  | [] => []
  | a::r => (if p a then [f l a r] else []) ++ selections p f (l++[a]) r

theorem selections_eq {A B} (p : A → Bool) (f : List (A×Bool) → B) (l r : List A) :
    ((rowsFrom l r).filter (picked p).apply).map f = selections p (fun l a r => f (mark l a r)) l r := by
  induction r generalizing l with
  | nil => simp [rowsFrom, selections]
  | cons a r ih =>
    rw [rowsFrom]
    change (((mark l a r)::rowsFrom (l++[a]) r).filter (picked p).apply).map f=_
    cases h : p a <;> simp [selections,picked_mark,h,ih]

theorem selected_length {A} (p : A → Bool) (xs : List A) :
    (positions (picked p) xs).length = (xs.filter p).length := by
  have h (l r : List A) :
      ((rowsFrom l r).filter (picked p).apply).length = (r.filter p).length := by
    induction r generalizing l with
    | nil => simp [rowsFrom]
    | cons a r ih =>
      rw [rowsFrom]
      change (((mark l a r)::rowsFrom (l++[a]) r).filter (picked p).apply).length=_
      cases e : p a <;> simp [picked_mark,e,ih]
  exact h [] xs

theorem selections_congr {A B} {p : A → Bool} {f g : List A → A → List A → B} (l r : List A)
    (h : ∀ pre a post, l++r=pre++a::post → p a=true → f pre a post=g pre a post) :
    selections p f l r=selections p g l r := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    cases e : p a <;> simp [selections,e,h l a r rfl,ih (l++[a]) (by
      intro pre b post eq hb; apply h pre b post _ hb; simpa [List.append_assoc] using eq)]

theorem positions_map {A B} (f : A → B) (p : B → Bool) (w : List A) :
    (positions (picked (p ∘ f)) w).map (List.map (flagMap f)) = positions (picked p) (w.map f) := by
  have q (l r : List A) : (((rowsFrom l r).filter (picked (p ∘ f)).apply).map
      (List.map (flagMap f))) = ((rowsFrom (l.map f) (r.map f)).filter (picked p).apply) := by
    induction r generalizing l with
    | nil => simp [rowsFrom]
    | cons a r ih =>
      simp only [List.map_cons, rowsFrom]
      change ((mark l a r::rowsFrom (l++[a]) r).filter _).map _ = (mark (l.map f) (f a) (r.map f)::
        rowsFrom (l.map f++[f a]) (r.map f)).filter _
      cases h : p (f a) <;> simp [picked_mark, Function.comp_def, h] <;>
        simpa only [List.map_append, List.map_cons, List.map_nil, Function.comp_def] using
          ih (l ++ [a])
  exact q [] w

theorem selected_base {A} (p : A → Bool) (w : List A) {v} (h : v ∈ positions (picked p) w) :
    v.map Prod.fst=w := by
  have z := row_base [] w v (List.mem_filter.mp h).1
  simpa using z

theorem tally_value {A} (g : Observe (A×Bool) Bool) (w : List A) (v : ℕ → ℝ) :
    ((tally g).tree w).val v = ((positions g w).length : ℝ) := by
  have h (ws : List (List (A×Bool))) :
      (ws.foldr (fun _ t => Term.add (.const 1) t) (.const 0)).val v = (ws.length : ℝ) := by
    induction ws with
    | nil => norm_num [Term.val]
    | cons a r ih => simp [Term.val,ih,add_comm]
  exact h _

theorem constant_sum_bounds {A} (g : Observe (A×Bool) Bool) (p : TermP (A×Bool))
    (h : ∀ w, (p.tree w).maxVar=0 ∧ (p.tree w).degree=0) (w : List A) :
    ((TermP.sum g p).tree w).maxVar=0 ∧ ((TermP.sum g p).tree w).degree=0 := by
  have aux (xs : List (List (A×Bool))) :
      let t := xs.foldr (fun v e => Term.add (p.tree v) e) (.const 0)
      t.maxVar=0 ∧ t.degree=0 := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a r ih => simp only [List.foldr_cons,Term.maxVar,Term.degree,(h a).1,(h a).2,
        Nat.zero_max]; exact ih
  exact aux _

theorem tally_closed {A} (g : Observe (A×Bool) Bool) (w : List A) :
    ((tally g).tree w).maxVar=0 ∧ ((tally g).tree w).degree=0 :=
  constant_sum_bounds g _ (fun _ => ⟨rfl,rfl⟩) w

theorem displacement_closed {A} (read : A → Cell) (sel : A → Bool) (w : List A) :
    ((displacement read sel).tree w).maxVar=0 ∧ ((displacement read sel).tree w).degree=0 := by
  simp [displacement,TermP.sub,TermP.add,TermP.mul,TermP.fixed,Term.maxVar,Term.degree,tally_closed]

/-- Number of qualifying positions strictly preceding a selected position.
On general inputs this counts positions before the *last* selection. -/
def prior {A} (p hit : A → Bool) : List A → ℕ
  | [] => 0
  | a::r => (if p a && r.any hit then 1 else 0) + prior p hit r

theorem precedes_mark {A} (p hit : A → Bool) (l : List A) (a : A) (r : List A) :
    (precedes (fun t : A×Bool => t.2 && p t.1) (hit ∘ Prod.fst)).apply (mark l a r) =
    (p a && r.any hit) := by
  let update (t : A × Bool) (s : Bool × Bool) :=
    (hit t.1 || s.1, s.2 || ((t.2 && p t.1) && s.1))
  have off (xs : List A) (s : Bool×Bool) :
      (xs.map (fun a => (a,false))).foldr update s = (xs.any hit || s.1,s.2) := by
    induction xs with
    | nil => cases s; rfl
    | cons a xs ih =>
      change update (a, false) ((xs.map (fun b => (b, false))).foldr update s) = _
      rw [ih]
      simp [update, List.any_cons, Bool.or_assoc]
  change ((mark l a r).foldr update (false,false)).2 = _
  rw [mark, List.foldr_append, List.foldr_cons, off, off]
  simp [update]

theorem earlier_length {A} (p hit : A → Bool) (w : List A) :
    (positions (precedes (fun t : A×Bool => t.2 && p t.1) (hit ∘ Prod.fst)) w).length =
    prior p hit w := by
  let g := precedes (fun t : A×Bool => t.2 && p t.1) (hit ∘ Prod.fst)
  have aux (l r : List A) : ((rowsFrom l r).filter g.apply).length = prior p hit r := by
    induction r generalizing l with
    | nil => simp [rowsFrom, prior]
    | cons a r ih =>
      rw [rowsFrom]
      change ((mark l a r::rowsFrom (l++[a]) r).filter g.apply).length=_
      cases e : p a && r.any hit <;> simp [g,precedes_mark,e,prior,ih,add_comm]
  exact aux [] w

theorem prior_map {A B} (f : A → B) (p h : B → Bool) (xs : List A) :
    prior (p ∘ f) (h ∘ f) xs = prior p h (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [prior, List.map_cons, List.any_map]
    rw [ih]
    rfl

theorem prior_mark {A} (p : A → Bool) (l : List A) (a : A) (r : List A) :
    prior (p ∘ Prod.fst) Prod.snd (mark l a r)=(l.filter p).length := by
  have off (xs : List A) : prior (p ∘ Prod.fst) Prod.snd (xs.map fun b => (b, false)) = 0 := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [prior, List.any_map, Function.comp_def] at ih ⊢; exact ih
  induction l with
  | nil => simpa [mark, prior, List.any_map, Function.comp_def] using off r
  | cons b l ih => cases h : p b <;>
      simp [mark,prior,List.any_append,List.any_map,Function.comp_def,h] at ih ⊢ <;> omega

def indexValue {A} (read : A → Cell) (sel : A → Bool) (w : List A) : ℤ :=
  (prior (shift ∘ read) sel w : ℤ) - ((w.filter (leftMark ∘ read)).length : ℤ)

theorem displacement_value {A} (read : A → Cell) (sel : A → Bool) (w : List A) (v : ℕ → ℝ) :
    ((displacement read sel).tree w).val v = (indexValue read sel w : ℝ) := by
  simp [displacement,indexValue,TermP.sub,TermP.add,TermP.mul,TermP.fixed,Term.val,tally_value,
    selected_length,sub_eq_add_neg]
  exact earlier_length (shift ∘ read) sel w

theorem index_map {A B} (f : A → B) (read : B → Cell) (sel : B → Bool) (w : List A) :
    indexValue (read ∘ f) (sel ∘ f) w = indexValue read sel (w.map f) := by
  simp only [indexValue,← prior_map,List.filter_map,Function.comp_assoc,List.length_map]

end IsohedralPolycube.PositionValues
