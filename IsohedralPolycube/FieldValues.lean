module

public import IsohedralPolycube.PhysicalTerms

@[expose] public section

namespace IsohedralPolycube.FieldValues
open PhysicalSource PhysicalTerms ObservedFields TemplateSyntax TemplateProgram BlockLoops TemplateInput Search

/-- Retain precisely the interiors of the marked source rows. -/
def segment {A} (read : A → Cell) (which : A → Bool) (s : Bool) : List A → List Cell
  | [] => []
  | a::r => if row (read a) then segment read which (which a) r else
      if s then read a :: segment read which true r else segment read which false r

theorem digit_segment {A} (read : A → Cell) (which : A → Bool) (j : Axis) (s : Bool) (xs : List A) :
    collect (active read which) (fun s a => digit j s (read a)) s xs =
    (segment read which s xs).filterMap (digit j true) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases h : read a with
    | data t => cases t <;> cases s <;>
        simp [segment,collect,active,h,row,digit,ih] <;> split <;> simp_all
    | _ => cases s <;> simp [segment,collect,active,h,row,digit,ih]

theorem sign_segment {A} (read : A → Cell) (which : A → Bool) (j : Axis) (xs : List A) :
    (sign read which j).apply xs = (segment read which false xs).any (minusSign j true) := by
  let step := fun (s : Bool×Bool) (a : A) => (active read which s.1 a,s.2 || minusSign j s.1 (read a))
  have aux (q b : Bool) : (xs.foldl step (q,b)).2 =
      b || (segment read which q xs).any (minusSign j true) := by
    induction xs generalizing q b with
    | nil => cases b <;> rfl
    | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [show step (q,b) a = (active read which q a,b || minusSign j q (read a)) from rfl,ih]
      cases h : read a with
      | data t => cases t <;> cases q <;> cases b <;>
          simp [segment,active,h,row,minusSign,Bool.or_assoc]
      | _ => cases q <;> cases b <;> simp [segment,active,h,row,minusSign]
  simpa [sign,left_apply,step] using aux false false

def signedTerm (minus : Bool) (w : Word) : Term :=
  if minus then .mul (.const (-1)) (horner w) else horner w

theorem coordinate_tree {A} (read : A → Cell) (which : A → Bool) (j : Axis) (xs : List A) :
    (coordinate read which j).tree xs =
    signedTerm ((segment read which false xs).any (minusSign j true))
      ((segment read which false xs).filterMap (digit j true)) := by
  simp only [coordinate,TermP.choose,TermP.fixed,TermP.mul,magnitude,collect_marks,digit_segment,sign_segment,
    signedTerm]

theorem segment_map {A B} (f : A → B) (read : B → Cell) (which : B → Bool)
    (xs : List A) (s : Bool) :
    segment (read ∘ f) (which ∘ f) s xs = segment read which s (xs.map f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,segment,Function.comp_apply,ih]

theorem coordinate_map {A B} (f : A → B) (read : B → Cell) (which : B → Bool)
    (j : Axis) (xs : List A) :
    (coordinate (read ∘ f) (which ∘ f) j).tree xs = (coordinate read which j).tree (xs.map f) := by
  simp only [coordinate_tree,segment_map]

def body (z : Z3) : List Cell :=
  ((List.replicate 200000 Token.mark ++ coord 0 (z 0) ++ coord 1 (z 1) ++ coord 2 (z 2))).map .data

def pieces (zs : List Z3) : List Cell := zs.flatMap fun z => Cell.data .row :: body z

def header (s : List Z3) : List Cell :=
  .left :: .right :: (marks s).map (fun _ => .negative) ++ .origin ::
    (marks s).map (fun _ => .positive) ++ [Cell.data .left,Cell.data .right] ++
    (bits s.length).map (fun b => .data (.countBit b))

theorem cells_split (s : List Z3) : cells s = header s ++ pieces s := by
  have flat (r : List Z3) : (r.flatMap voxel).map Cell.data = pieces r := by
    induction r with
    | nil => rfl
    | cons z zs ih => simp [pieces,voxel,body,List.flatMap_cons,List.map_append,ih,List.append_assoc] at *
  simp [cells,source,header,List.map_append,List.map_map,Function.comp_def,flat,List.append_assoc]

theorem body_no_rows (z : Z3) : ∀ a ∈ body z, row a=false := by
  intro a ha
  simp [body,coord,List.mem_append,List.mem_map,List.mem_replicate] at ha
  grind [row]

theorem header_no_rows (s : List Z3) : ∀ a ∈ header s, row a=false := by
  intro a ha
  simp [header,List.mem_append,List.mem_map] at ha
  grind [row]

def off {A} (xs : List A) := xs.map (fun a => (a,false))

theorem off_prefix (l : List Cell) (rest : List (Cell×Bool)) :
    segment Prod.fst Prod.snd false (off l++rest) = segment Prod.fst Prod.snd false rest := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : row a <;> simpa [off,segment,h] using ih

theorem in_body (xs : List Cell) (no : ∀ a ∈ xs, row a=false) (rest : List (Cell×Bool)) :
    segment Prod.fst Prod.snd true (off xs++rest) = xs++segment Prod.fst Prod.snd true rest := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := no a (by simp)
    simp only [off,List.map_cons,List.cons_append,segment,ha,Bool.false_eq_true,↓reduceIte]
    exact congrArg (a::·) (ih (fun b hb => no b (by simp [hb])))

theorem one_segment (l : List Cell) (z : Z3) (zs : List Z3) :
    segment Prod.fst Prod.snd false (mark l (.data .row) (body z++pieces zs)) = body z := by
  change segment Prod.fst Prod.snd false (off l++(.data .row,true)::off (body z++pieces zs)) = _
  rw [off_prefix]
  change segment Prod.fst Prod.snd true (off (body z++pieces zs)) = _
  rw [show off (body z++pieces zs)=off (body z)++off (pieces zs) by simp [off],in_body _ (body_no_rows z)]
  cases zs with
  | nil => simp [pieces,off,segment]
  | cons a r =>
    change body z ++ segment Prod.fst Prod.snd false (off (body a++pieces r)) = _
    rw [← List.append_nil (off (body a++pieces r)),off_prefix]
    simp [segment]

private theorem fields_digit (j k : Axis) (a : ℤ) :
    ((coord k a).map Cell.data).filterMap (digit j true) =
    if k=j then bits a.natAbs else [] := by
  by_cases eq : k=j <;> simp [coord,digit,List.filterMap_map,List.filterMap_eq_nil_iff,eq,Function.comp_def]

private theorem fields_sign (j k : Axis) (a : ℤ) :
    ((coord k a).map Cell.data).any (minusSign j true) = ((k==j) && decide (a<0)) := by
  simp [coord,minusSign,List.any_map,Function.comp_def]

theorem one_coordinate (l : List Cell) (z : Z3) (zs : List Z3) (j : Axis) :
    (coordinate Prod.fst Prod.snd j).tree (mark l (.data .row) (body z++pieces zs)) =
    signedTerm (decide (z j<0)) (bits (z j).natAbs) := by
  rw [coordinate_tree,one_segment]
  have bitMark : ((List.replicate 200000 Token.mark).map Cell.data).filterMap (digit j true) = [] := by
    simp [List.filterMap_eq_nil_iff,List.mem_replicate,digit]
  have negMark : ((List.replicate 200000 Token.mark).map Cell.data).any (minusSign j true) = false := by
    simp [minusSign]
  fin_cases j <;> simp [body,List.map_append,List.filterMap_append,fields_digit,fields_sign,bitMark,negMark]

theorem signed_value (z : ℤ) (v : ℕ → ℝ) :
    (signedTerm (decide (z<0)) (bits z.natAbs)).val v = z := by
  rw [signedTerm]
  cases z with
  | ofNat n => simp [horner_value,CarryTape.bits_value]
  | negSucc n => simp [Term.val,horner_value,CarryTape.bits_value]

theorem coordinate_closed {A} (read : A → Cell) (which : A → Bool) (j : Axis) (xs : List A) :
    ((coordinate read which j).tree xs).maxVar=0 ∧ ((coordinate read which j).tree xs).degree=0 := by
  rw [coordinate_tree]
  unfold signedTerm
  split <;> simp [horner_bounds,Term.maxVar,Term.degree]

end IsohedralPolycube.FieldValues
