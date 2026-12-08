module
public import IsohedralPolycube.FieldValues
public import IsohedralPolycube.PositionValues
@[expose] public section
namespace IsohedralPolycube.SourceValues
open ObservedFields FieldValues PositionValues PhysicalSource PhysicalTerms TemplateProgram TemplateSyntax BlockLoops Search

def wordValue (b : Bool) (w : Word) : ℤ :=
  if b then -(CarryTape.value w : ℤ) else (CarryTape.value w : ℤ)

def voxelValue {A} (read : A → Cell) (sel : A → Bool) (xs : List A) : Z3 := fun j =>
  let field := segment read sel false xs
  wordValue (field.any (minusSign j true)) (field.filterMap (digit j true))

theorem coordinate_value {A} (read : A → Cell) (sel : A → Bool) (xs : List A)
    (j : Axis) (v : ℕ → ℝ) : ((coordinate read sel j).tree xs).val v = voxelValue read sel xs j := by
  rw [coordinate_tree]
  simp only [voxelValue,signedTerm,wordValue]
  split <;> simp [Term.val,horner_value]

theorem voxel_map {A B} (f : A → B) (read : B → Cell) (sel : B → Bool) (w : List A) :
    voxelValue (read ∘ f) (sel ∘ f) w = voxelValue read sel (w.map f) := by
  funext j; simp only [voxelValue,segment_map]

theorem voxel_entry (l : List Cell) (z : Z3) (zs : List Z3) :
    voxelValue Prod.fst Prod.snd (mark l (.data .row) (body z++pieces zs)) = z := by
  funext j
  have h := coordinate_value Prod.fst Prod.snd (mark l (.data .row) (body z++pieces zs)) j (fun _ => 0)
  rw [one_coordinate,signed_value] at h
  exact_mod_cast h.symm

theorem skip_entries {A B} (p : A → Bool) (f : List A → A → List A → B) (l skip r : List A)
    (h : ∀ a ∈ skip, p a=false) :
    selections p f l (skip++r)=selections p f (l++skip) r := by
  induction skip generalizing l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append,selections,h a (by simp),Bool.false_eq_true,↓reduceIte,List.nil_append]
    simpa only [List.append_assoc,List.singleton_append] using ih (l++[a]) (fun x hx => h x (by simp [hx]))

theorem all_voxels (s : List Z3) :
    (positions (picked row) (cells s)).map (voxelValue Prod.fst Prod.snd)=s := by
  let f := fun (l : List Cell) (a : Cell) (r : List Cell) => voxelValue Prod.fst Prod.snd (mark l a r)
  have data (l : List Cell) (zs : List Z3) : selections row f l (pieces zs)=zs := by
    induction zs generalizing l with
    | nil => rfl
    | cons z zs ih =>
      change selections row f l (Cell.data .row::(body z++pieces zs))=_
      simp only [selections,row,↓reduceIte,List.singleton_append,f,voxel_entry]
      rw [skip_entries _ _ _ _ _ (body_no_rows z),ih]
  change (((rowsFrom [] (cells s)).filter (picked row).apply).map _)=_
  rw [selections_eq,cells_split,skip_entries _ _ _ _ _ (header_no_rows s),data]

theorem row_values {A} (read : A → Cell) {w : List A} {s : List Z3} (good : w.map read=cells s) :
    (positions (picked (row ∘ read)) w).map (voxelValue (read ∘ Prod.fst) Prod.snd)=s := by
  have h := congrArg (List.map (voxelValue Prod.fst Prod.snd)) (positions_map read row w)
  rw [good,all_voxels] at h
  have values : (voxelValue Prod.fst Prod.snd ∘ List.map (flagMap read)) =
      voxelValue (read ∘ Prod.fst) Prod.snd :=
    funext fun xs => (voxel_map (flagMap read) Prod.fst Prod.snd xs).symm
  simpa only [List.map_map, values] using h

theorem voxel_count {A} (read : A → Cell) {w : List A} {s : List Z3} (good : w.map read=cells s)
    (v : ℕ → ℝ) : ((count read).tree w).val v=(s.length : ℝ) := by
  rw [count,tally_value,← row_values read good,List.length_map]

theorem centroid_sum {A} (read : A → Cell) {w : List A} {s : List Z3} (good : w.map read=cells s)
    (j : Axis) (v : ℕ → ℝ) :
    ((sumCoordinates read j).tree w).val v=(s.map fun z => (z j : ℝ)).sum := by
  let rr := read ∘ (Prod.fst : A×Bool → A)
  let t := coordinate rr Prod.snd j
  have add (us : List (List (A×Bool))) :
      (us.foldr (fun u e => Term.add (t.tree u) e) (.const 0)).val v =
        (us.map fun u => (voxelValue rr Prod.snd u j : ℝ)).sum := by
    induction us with
    | nil => norm_num [Term.val]
    | cons a r ih => simp only [List.foldr_cons,Term.val,List.map_cons,List.sum_cons,ih,t,coordinate_value]
  change Term.val v ((positions (picked (row ∘ read)) w).foldr
    (fun u e => Term.add (t.tree u) e) (.const 0)) = _
  rw [add,← row_values read good,List.map_map]
  rfl

theorem centroid_closed {A} (read : A → Cell) (w : List A) (j : Axis) :
    ((sumCoordinates read j).tree w).maxVar=0 ∧ ((sumCoordinates read j).tree w).degree=0 :=
  constant_sum_bounds _ _ (coordinate_closed _ _ j) _

end IsohedralPolycube.SourceValues
