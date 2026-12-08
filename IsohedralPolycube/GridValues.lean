module

public import IsohedralPolycube.PositionValues
public import IsohedralPolycube.PhysicalSentence

@[expose] public section
namespace IsohedralPolycube.GridValues
open ObservedFields PositionValues PhysicalSource PhysicalTerms TemplateProgram TemplateSyntax BlockLoops
open Search PhysicalSentence

abbrev Label := ℤ × Bool
def labelOf (z : ℤ) : Label := (z,decide (z=0))
def label {A} (read : A → Cell) (sel : A → Bool) (w : List A) : Label :=
  (indexValue read sel w,w.any (fun a => sel a && zeroMark (read a)))

theorem label_map {A B} (f : A → B) (r : B → Cell) (sel : B → Bool) (w : List A) :
    label (r ∘ f) (sel ∘ f) w = label r sel (w.map f) := by
  unfold label
  rw [index_map]
  simp [List.any_map, Function.comp_def]

def indexed {A B} (f : ℕ → A → B) (k : ℕ) : List A → List B
  | [] => []
  | a::r => f k a::indexed f (k+1) r

@[simp] theorem indexed_length {A B} (f : ℕ → A → B) (k : ℕ) (r : List A) :
    (indexed f k r).length=r.length := by
  induction r generalizing k with | nil => rfl | cons a r ih => simp [indexed,ih]

theorem indexed_get {A B} (f : ℕ → A → B) (k : ℕ) (r : List A) (i : ℕ) (h : i<r.length) :
    (indexed f k r)[i]'(by simpa using h)=f (k+i) r[i] := by
  induction r generalizing k i with
  | nil => simp at h
  | cons a r ih =>
    cases i with
    | zero => simp [indexed]
    | succ i => simpa [indexed,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+1) i (by simpa using h)

def radius (xs : List Cell) := (xs.filter leftMark).length

theorem label_mark (l : List Cell) (a : Cell) (r : List Cell) :
    label Prod.fst Prod.snd (mark l a r)=
    (((l.filter shift).length : ℤ) - radius (l++a::r),zeroMark a) := by
  have none (w : List Cell) : (w.any fun _ => false) = false :=
    List.any_eq_false.mpr (by simp)
  unfold label indexValue radius
  rw [prior_mark]
  simp [mark, List.filter_append, List.filter_cons, List.any_append, List.any_map,
    List.filter_map, Function.comp_def, none]
  split <;> simp_all

theorem indexed_labels (w : List Cell) :
    (positions (picked shift) w).map (label Prod.fst Prod.snd) =
    indexed (fun k c => ((k : ℤ)-radius w,zeroMark c)) 0 (w.filter shift) := by
  have walk (l r : List Cell) (eq : l++r=w) :
      selections shift (fun l a r => label Prod.fst Prod.snd (mark l a r)) l r =
      indexed (fun k c => ((k : ℤ)-radius w,zeroMark c)) (l.filter shift).length (r.filter shift) := by
    induction r generalizing l with
    | nil => rfl
    | cons a r ih =>
      have e : (l++[a])++r=w := by simpa [List.append_assoc] using eq
      rw [selections, ih (l ++ [a]) e]
      cases h : shift a <;> simp [h, label_mark, eq, List.filter_append, indexed]
  change (((rowsFrom [] w).filter _).map _)=_
  rw [selections_eq]
  exact walk [] w (by simp)

def strip (m : ℕ) : List Cell := List.replicate m .negative ++ .origin :: List.replicate m .positive

theorem strips (s : List Z3) :
    (cells s).filter shift=strip (200000*s.length) ∧ radius (cells s)=200000*s.length := by
  have ms (xs : List Z3) : (marks xs).length=200000*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (List.replicate 200000 () ++ marks xs).length = 200000 * (xs.length + 1)
      simp only [List.length_append, List.length_replicate, ih]
      omega
  have c (xs : List Unit) (t : Cell) : xs.map (fun _ => t)=List.replicate xs.length t := by simp
  have d (xs : List TemplateInput.Token) :
      (xs.map Cell.data).filter shift=[] ∧ (xs.map Cell.data).filter leftMark=[] := by
    simp [List.filter_eq_nil_iff,List.mem_map,shift,leftMark]
  have sn (n : ℕ) : (List.replicate n Cell.negative).filter shift = List.replicate n Cell.negative :=
    List.filter_replicate_of_pos rfl
  have sp (n : ℕ) : (List.replicate n Cell.positive).filter shift = List.replicate n Cell.positive :=
    List.filter_replicate_of_pos rfl
  have ln (n : ℕ) :
      (List.replicate n Cell.negative).filter leftMark = List.replicate n Cell.negative :=
    List.filter_replicate_of_pos rfl
  simp [cells, radius, strip, List.filter_append, List.filter_cons, c, ms, d, sn, sp, ln, shift, leftMark]

theorem strip_labels (m : ℕ) :
    indexed (fun k c => ((k : ℤ)-m,zeroMark c)) 0 (strip m)=(boundedIntegers m).map labelOf := by
  apply List.ext_getElem
  · simp [strip,boundedIntegers]; omega
  · intro i hi hj
    rw [indexed_get _ _ _ _ (by simpa only [indexed_length] using hi)]
    simp only [List.getElem_map,List.getElem_range,Nat.zero_add,labelOf,boundedIntegers]
    congr 1
    rcases lt_trichotomy i m with h|rfl|h
    · have left : i < (List.replicate m Cell.negative).length := by simpa using h
      simp [strip,List.getElem_append_left left,zeroMark,show (i:ℤ)-(m:ℤ)≠0 by omega]
    · simp [strip,List.getElem_append_right,zeroMark]
    · have right : (List.replicate m Cell.negative).length ≤ i := by simp; omega
      obtain ⟨k,hk⟩ : ∃ k, i-m=k+1 := ⟨i-m-1,by omega⟩
      simp [strip,List.getElem_append_right right,hk,zeroMark,show (i:ℤ)-(m:ℤ)≠0 by omega]

def items {A} (read : A → Cell) (w : List A) := positions (picked (shift ∘ read)) w
def axisLabel {A} (read : A → Cell) (w : List (A×Bool)) := label (read ∘ Prod.fst) Prod.snd w

theorem item_values {A} (read : A → Cell) {w : List A} {s : List Z3} (h : w.map read=cells s) :
    (items read w).map (axisLabel read)=(boundedIntegers (200000*s.length)).map labelOf := by
  have eq := congrArg (List.map (label Prod.fst Prod.snd)) (positions_map read shift w)
  rw [h,indexed_labels,(strips s).1,(strips s).2,strip_labels] at eq
  rw [List.map_map] at eq
  have mapped : label Prod.fst Prod.snd ∘ List.map (flagMap read) = axisLabel read :=
    funext fun ws => (label_map (flagMap read) Prod.fst Prod.snd ws).symm
  rw [mapped] at eq
  exact eq

abbrev Labels := Axis → Label

def tripleLabel {A} (read : A → Cell) (w : List (Triple A)) : Labels :=
  fun i => label (read ∘ forget) (axisSelect i) w

def gridValue {A} (read : A → Cell) (w : List (Triple A)) : Z3 := fun j => (tripleLabel read w j).1

def canon (z : Z3) : Labels := fun j => labelOf (z j)

theorem member_base {A} (r : A → Cell) {w : List A} {u} (hu : u∈items r w) :
    u.map Prod.fst=w := selected_base _ _ hu

theorem grid_base {A} (r : A → Cell) {w : List A} {z} (hz : z∈grid r w) : z.map forget=w := by
  obtain ⟨u,hu,v,hv,hz⟩ : ∃ u ∈ items r w, ∃ v ∈ items (r ∘ Prod.fst) u, z∈items ((r ∘ Prod.fst) ∘ Prod.fst) v := by
    simpa only [grid, List.mem_flatMap, items, Function.comp_def] using hz
  have a := member_base r hu
  have b := member_base (r ∘ Prod.fst) hv
  have c := member_base ((r ∘ Prod.fst) ∘ Prod.fst) hz
  exact (show z.map forget=((z.map Prod.fst).map Prod.fst).map Prod.fst by simp [forget,List.map_map]).trans
    (by rw [c,b,a])

theorem grid_labels {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) :
    (grid r w).map (tripleLabel r) = (shifts (200000*s.length)).map canon := by
  let r1 := r ∘ (Prod.fst : A×Bool → A)
  let r2 := r1 ∘ (Prod.fst : (A×Bool)×Bool → A×Bool)
  let vals := (boundedIntegers (200000*s.length)).map labelOf
  have a := item_values r good
  have bx {u} (hu : u∈items r w) : u.map r1=cells s := by
    simpa only [r1,List.map_map] using (congrArg (List.map r) (member_base r hu)).trans good
  have cx {u v} (hu : u∈items r w) (hv : v∈items r1 u) : v.map r2=cells s := by
    simpa only [r2,List.map_map] using (congrArg (List.map r1) (member_base r1 hv)).trans (bx hu)
  have tuple {u v t} (hv : v∈items r1 u) (ht : t∈items r2 v) :
      tripleLabel r t = ![axisLabel r u,axisLabel r1 v,axisLabel r2 t] := by
    funext j
    have c := member_base r2 ht
    have b := member_base r1 hv
    fin_cases j
    · change label ((r1 ∘ Prod.fst) ∘ Prod.fst) ((Prod.snd ∘ Prod.fst) ∘ Prod.fst) t=_
      rw [label_map,c,label_map,b]; rfl
    · change label (r2 ∘ Prod.fst) (Prod.snd ∘ Prod.fst) t=_
      rw [label_map,c]; rfl
    · rfl
  have third {u v} (hu : u∈items r w) (hv : v∈items r1 u) :
      (items r2 v).map (tripleLabel r)=vals.map fun c => ![axisLabel r u,axisLabel r1 v,c] := by
    rw [show vals=(items r2 v).map (axisLabel r2) from (item_values r2 (cx hu hv)).symm,List.map_map]
    exact List.map_congr_left (fun t ht => tuple hv ht)
  have flat_image {X Y Z : Type} (xs : List X) (f : X→Y) (ys : List Y)
      (eq : xs.map f=ys) (g : Y→List Z) :
      xs.flatMap (fun x => g (f x))=ys.flatMap g := by
    subst ys; simp [List.flatMap_map]
  have second {u} (hu : u∈items r w) :
      ((items r1 u).flatMap (items r2)).map (tripleLabel r)=
      vals.flatMap fun b => vals.map fun c => ![axisLabel r u,b,c] := by
    rw [List.map_flatMap]
    calc
      _ = (items r1 u).flatMap (fun v => vals.map fun c => ![axisLabel r u,axisLabel r1 v,c]) :=
        List.flatMap_congr fun v hv => third hu hv
      _ = _ := flat_image (items r1 u) (axisLabel r1) vals (item_values r1 (bx hu))
        (fun b => vals.map fun c => ![axisLabel r u, b, c])
  have tup (a b c : ℤ) : canon (![a,b,c] : Z3) = ![labelOf a,labelOf b,labelOf c] := by
    funext j; fin_cases j <;> rfl
  change ((items r w).flatMap (fun u => (items r1 u).flatMap (items r2))).map (tripleLabel r)=_
  rw [List.map_flatMap]
  calc
    _ = (items r w).flatMap (fun u => vals.flatMap fun b => vals.map fun c => ![axisLabel r u,b,c]) :=
      List.flatMap_congr fun u hu => second hu
    _ = vals.flatMap (fun a => vals.flatMap fun b => vals.map fun c => ![a,b,c]) :=
      flat_image (items r w) (axisLabel r) vals a
        (fun a => vals.flatMap fun b => vals.map fun c => ![a, b, c])
    _ = _ := by simp [vals,shifts,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,tup]

theorem grid_values {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s) :
    (grid r w).map (gridValue r) = shifts (200000*s.length) := by
  have eq := congrArg (List.map (fun (f : Labels) (j : Axis) => (f j).1)) (grid_labels r good)
  change List.map (fun t j => (tripleLabel r t j).1) (grid r w) = _
  simpa [canon, labelOf, List.map_map, Function.comp_def] using eq

theorem zero_iff {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    {t} (ht : t∈grid r w) : (allZero r).apply t=true ↔ gridValue r t=0 := by
  have mem := List.mem_map_of_mem (f := tripleLabel r) ht
  rw [grid_labels r good] at mem
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
  have each (j : Axis) : (tripleLabel r t j).2=decide (gridValue r t j=0) := by
    change (tripleLabel r t j).2=decide ((tripleLabel r t j).1=0)
    rw [← eq]; rfl
  change ((zip (zip (origin r 0) (origin r 1) _) (origin r 2) _).apply t)=true ↔ _
  simp only [zip_apply,origin,any_apply]
  change ((tripleLabel r t 0).2 && (tripleLabel r t 1).2 && (tripleLabel r t 2).2)=true ↔ _
  rw [each,each,each]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩; funext j; fin_cases j <;> assumption
  · intro e; simp [e]

end IsohedralPolycube.GridValues
