module

public import IsohedralPolycube.TemplateInput

@[expose] public section

namespace IsohedralPolycube.PhysicalSource

open SymbolSweep BlockLoops TemplateInput

/-- The search offsets are enumerated once in their required order,
including a designated zero position. Each data record follows both
halves of the offset range. -/
inductive Cell where
  | left | right | negative | origin | positive | data (t : Token)
  deriving Fintype, DecidableEq

def marks (s : List Z3) : List Unit := s.flatMap fun _ => List.replicate 200000 ()

def cells (s : List Z3) : List Cell :=
  .left :: .right :: (marks s).map (fun _ => .negative) ++ .origin ::
    (marks s).map (fun _ => .positive) ++ (TemplateInput.source s).map .data

private inductive Pass where | first | second | third | fourth | done
  deriving DecidableEq

private instance : Fintype Pass :=
  ⟨{.first, .second, .third, .fourth, .done}, by intro p; cases p <;> simp⟩

private def step : Pass → Option Token → Pass × List (Option Cell)
  | .first,none => (.second,[none,some .left,some .right])
  | .second,none => (.third,[some .origin])
  | .third,none => (.fourth,[])
  | .fourth,none => (.done,[])
  | .second,some .mark => (.second,[some .negative])
  | .third,some .mark => (.third,[some .positive])
  | .fourth,some t => (.fourth,[some (.data t)])
  | q,_ => (q,[])

private theorem pass_segment {A B Q} (q : Q) (p : Q → A → Q × List B) (f : A → List B)
    (xs suffix : List A) (pass : ∀ a ∈ xs, p q a=(q,f a)) :
    mapState p q (xs++suffix) = xs.flatMap f ++ mapState p q suffix := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [mapState,pass a (by simp),List.flatMap_cons,ih (fun y hy => pass y (by simp [hy])),
      List.append_assoc]

private theorem count_marks (s : List Z3) : ((TemplateInput.source s).filter (· == .mark)).length =
    (marks s).length := by
  have noMarks {A : Type} (f : A → Token) (hf : ∀ a, f a ≠ .mark) (xs : List A) :
      ((xs.map f).filter (· == .mark)) = [] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [hf a, ih]
  have block : (rowMarks.val.filter (· == .mark)).length = 200000 := by
    rw [rowMarks_eq, List.filter_replicate_of_pos (by rfl), List.length_replicate]
  have single (z : Z3) : ((voxel z).filter (· == .mark)).length = 200000 := by
    have c (j : Axis) : ((coord j (z j)).filter (· == .mark)) = [] := by
      have h := noMarks (Token.digit j) (by simp) (bits (z j).natAbs)
      simp [coord, h]
    simp only [voxel, List.cons_append, List.filter_cons, List.filter_append, c,
      List.append_nil, show (Token.row == Token.mark) = false from rfl,
      Bool.false_eq_true, ite_false, block]
  have cells (xs : List Z3) : ((xs.flatMap voxel).filter (· == .mark)).length = (marks xs).length := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      change ((voxel z ++ xs.flatMap voxel).filter (· == .mark)).length =
        (List.replicate 200000 () ++ marks xs).length
      simp only [List.filter_append, List.length_append, single, ih, List.length_replicate]
  have count : (((bits s.length).map Token.countBit).filter (· == .mark)) = [] := by
    exact noMarks Token.countBit (by simp) (bits s.length)
  simp [TemplateInput.source,List.filter_append,count,cells]

private theorem render (s : List Z3) :
    let w := frame (TemplateInput.source s)
    mapState step .first (w++w++(w++w)) = frame (cells s) := by
  let u := (TemplateInput.source s).map some
  let w := none::u
  let pick (c : Cell) := fun t : Option Token =>
    if t=some .mark then [some c] else []
  have seg (q : Pass) (c : Cell) (h : ∀ t, step q (some t)=(q,pick c (some t))) (rest) :
      mapState step q (u++rest) = (marks s).map (fun _ => some c) ++ mapState step q rest := by
    rw [pass_segment q step (pick c) u rest (fun a ha => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha; exact h t)]
    congr 1
    have e (xs : List Token) :
        (xs.map some).flatMap (pick c) = List.replicate ((xs.filter (· == .mark)).length) (some c) := by
      induction xs with
      | nil => rfl
      | cons a xs ih => cases a <;> simp_all [pick,List.flatMap_cons,List.replicate_succ]
    rw [show u=(TemplateInput.source s).map some from rfl,e,count_marks]
    simp
  have se (r) := seg .second .negative (by intro t; cases t <;> rfl) r
  have th (r) := seg .third .positive (by intro t; cases t <;> rfl) r
  have fo (r) : mapState step .fourth (u++r) =
      (TemplateInput.source s).map (fun t => some (.data t)) ++ mapState step .fourth r := by
    rw [pass_segment .fourth step (fun t => t.toList.map (fun x => some (.data x))) u r (fun a ha => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha; rfl)]
    simp [u, List.flatMap_map, Function.comp_def, ← List.map_eq_flatMap]
  have stop (xs : List (Option Token)) : mapState step .done xs=[] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> simp [mapState,step,ih]
  change mapState step .first ((none::u)++(none::u)++((none::u)++(none::u)))=_
  simp only [List.cons_append,List.append_assoc,mapState,step,se,th,fo,stop]
  simp [frame,cells,List.map_append,List.map_map,Function.comp_def,List.append_assoc]

theorem cells_writer : PolynomialWriter voxelsCode (fun s => encode (frame (cells s))) := by
  let w := fun s => frame (TemplateInput.source s)
  have twice (v : List (Option Token)) : encode (v++v)=encode v++encode v := by
    simp [encode,List.flatMap_append]
  have a := TemplateInput.input_writer.comp
    (DuplicateTape.duplicate_writer.pull fun s => encode (w s))
  have b := a.comp (DuplicateTape.duplicate_writer.pull fun s => encode (w s)++encode (w s))
  have d := (letters_writer step .first).pull fun s => w s++w s++(w s++w s)
  have df : PolynomialWriter (fun s => (encode (w s)++encode (w s))++(encode (w s)++encode (w s)))
      (fun s => encode (frame (cells s))) := by
    simpa only [twice,w,render] using d
  exact b.comp df

end IsohedralPolycube.PhysicalSource
