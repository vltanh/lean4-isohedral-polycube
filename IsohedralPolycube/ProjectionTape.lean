module

public import IsohedralPolycube.MarkedPrint
public import IsohedralPolycube.NativeSubstitution

@[expose] public section
noncomputable section
namespace IsohedralPolycube.ProjectionTape

open Search Search.Projection.RootTemplates NativeSyntax MarkedPrint BlockLoops TemplateProgram SymbolSweep

private def strip {A} (xs : List A) := xs.map (fun a => (a,false))

theorem row_erase {A} {xs : List A} {w} (h : w∈rows xs) : w.map Prod.fst=xs := by
  have go (l r : List A) (h : w∈rowsFrom l r) : w.map Prod.fst=l++r := by
    induction r generalizing l with
    | nil => simp [rowsFrom] at h
    | cons a r ih =>
      rw [rowsFrom,List.mem_cons] at h
      rcases h with rfl|h
      · exact erase_mark l a r
      · simpa [List.append_assoc] using ih (l++[a]) h
  simpa using go [] xs h

theorem rows_natural {A B} (u : A → B) (xs : List A) :
    (rows xs).map (List.map (fun z => (u z.1,z.2)))=rows (xs.map u) := by
  have go (l r : List A) : (rowsFrom l r).map (List.map (fun z => (u z.1,z.2))) =
      rowsFrom (l.map u) (r.map u) := by
    induction r generalizing l with
    | nil => simp only [rowsFrom, List.map_nil]
    | cons a r ih =>
      simp only [rowsFrom,List.map_cons]
      congr 1
      · exact mark_commutes u l a r
      · simpa only [List.map_append,List.map_singleton] using ih (l++[a])
  exact go [] xs

private def gather : Bool → Token×Bool → Bool×List Token
  | false,(.zero,true) => (false,term (.const 0))
  | false,(.atom _,true) => (true,[.add])
  | false,_ => (false,[])
  | true,(.between,_) => (true,.mul :: term (.const (-1)))
  | true,(.endAtom,_) => (false,[])
  | true,(t,_) => (true,[t])

@[no_expose] def value (w : List (Token×Bool)) := mapState gather false w

/-- Use one finite sweep for a polynomial evaluation slot. A marked
comparison yields its left operand minus its right operand. -/
@[no_expose] def readValue {A} [Fintype A] (u : A → Token×Bool) (i : Fin 597) (j : ℕ) : Piece A :=
  (Piece.scan (fun s x =>
    let z := gather s x
    (z.1,z.2.flatMap (replace i j))) false).pull u

theorem readValue_out {A} [Fintype A] (u : A → Token×Bool) (i : Fin 597) (j : ℕ) (xs : List A) :
    (readValue u i j).out xs=(value (xs.map u)).flatMap (replace i j) := by
  have go (s : Bool) (w : List (Token×Bool)) :
      mapState (fun q x => ((gather q x).1,(gather q x).2.flatMap (replace i j))) s w =
      (mapState gather s w).flatMap (replace i j) := by
    induction w generalizing s with
    | nil => rfl
    | cons x w ih => simp [mapState,List.flatMap_append,ih]
  exact go false (xs.map u)

inductive Item where
  | zero (payload : List Token)
  | test (eq : Bool) (payload : List Token)
  | copy (c : Token)
  deriving DecidableEq

def classify (t : Option Token) (payload : List Token) : Option Item :=
  match t with
  | some .zero => some (.zero payload)
  | some (.atom eq) => some (.test eq payload)
  | some .bot => some (.copy .bot)
  | some .neg => some (.copy .neg)
  | some .disj => some (.copy .disj)
  | some .conj => some (.copy .conj)
  | _ => none

def item (w : List (Token×Bool)) := classify (atMark.apply w) (value w)

def catalog (xs : List Token) := (rows xs).filterMap item

def outline : Formula → List Item
  | .bot | .ex _ _ => [.copy .bot]
  | .eq a b => [.test true (term (sub a b))]
  | .le a b => [.test false (term (sub a b))]
  | .neg f => .copy .neg :: outline f
  | .conj f g => .copy .conj :: (outline f ++ outline g)
  | .disj f g => .copy .disj :: (outline f ++ outline g)

private theorem inactive (xs : List Token) :
    mapState gather false (strip xs)=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simpa [strip,mapState,gather] using ih

private theorem inactive_pre (xs : List Token) (r : List (Token×Bool)) :
    mapState gather false (strip xs ++ r)=mapState gather false r := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simpa [strip,mapState,gather] using ih

private theorem inside (t : Term) (r : List (Token×Bool)) :
    mapState gather true (strip (term t) ++ r)=term t ++ mapState gather true r := by
  have bits (w : Word) (r : List (Token×Bool)) :
      mapState gather true (strip (w.map Token.bit) ++ r)=w.map Token.bit ++ mapState gather true r := by
    induction w with
    | nil => rfl
    | cons b w ih => exact congrArg (Token.bit b :: ·) ih
  induction t generalizing r with
  | var k => rfl
  | const c => exact congrArg (Token.rat :: ·) (bits _ _)
  | add a b ha hb | mul a b ha hb =>
    simp only [term,strip,List.map_cons,List.map_append,List.cons_append,List.append_assoc,mapState,gather]
    change _ :: mapState gather true (strip (term a) ++ (strip (term b) ++ r))=_
    rw [ha,hb]

private def readAt (t : Token) (r : List Token) : Option Item :=
  classify (some t) (mapState gather false ((t,true)::strip r))

private theorem item_mark (l : List Token) (t : Token) (r : List Token) :
    item (marked l t r)=readAt t r := by
  rw [item, MarkedPrint.selected, readAt, value, marked]
  change classify (some t) (mapState gather false (strip l ++ (t, true) :: strip r)) = _
  rw [inactive_pre]

private def scan : List Token → List Item
  | [] => []
  | x::xs => (readAt x xs).toList ++ scan xs

private theorem catalog_scan (xs : List Token) : catalog xs=scan xs := by
  have go (l r : List Token) : (rowsFrom l r).filterMap item=scan r := by
    induction r generalizing l with
    | nil => simp only [rowsFrom, List.filterMap_nil, scan]
    | cons a r ih =>
      rw [rowsFrom, List.filterMap_cons]
      rw [show l.map (fun x => (x, false)) ++ (a, true) :: r.map (fun x => (x, false)) =
        marked l a r from rfl]
      rw [item_mark,ih]
      cases h : readAt a r <;> simp [scan,h]
  exact go [] xs

private theorem scan_term (t : Term) (r : List Token) : scan (term t ++ r)=scan r := by
  have bits (w : Word) (r : List Token) : scan (w.map Token.bit ++ r)=scan r := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  induction t generalizing r with
  | var i => rfl
  | const q => exact bits _ _
  | add a b ha hb | mul a b ha hb =>
    change scan ((term a ++ term b) ++ r)=_
    rw [List.append_assoc,ha,hb]

private theorem strip_cat (ls rs : List Token) : strip (ls ++ rs) = strip ls ++ strip rs := by
  unfold strip
  rw [List.map_append]

private theorem strip_next (t : Token) (ts : List Token) : strip (t :: ts) = (t, false) :: strip ts := rfl

private theorem scan_atom (e : Bool) (a b : Term) (r : List Token) :
    scan ((Token.atom e :: term a ++ .between :: term b ++ [.endAtom]) ++ r) =
    .test e (term (sub a b)) :: scan r := by
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  change (readAt (.atom e) _).toList ++ scan _=_
  have val : mapState gather false ((Token.atom e,true) ::
      strip (term a ++ (Token.between :: (term b ++ (Token.endAtom :: r))))) = term (sub a b) := by
    simp only [mapState, gather, List.singleton_append, strip_cat, strip_next]
    rw [inside]
    simp only [mapState,gather]
    rw [inside]
    simp only [mapState,gather,List.nil_append,inactive,sub,term]
    simp only [List.append_nil, List.cons_append]
  rw [show readAt (.atom e) _=some (.test e (term (sub a b))) from
    congrArg (fun z => some (Item.test e z)) val]
  simp only [Option.toList_some,List.singleton_append,scan_term]
  change _ :: scan (term b ++ .endAtom :: r)=_
  rw [scan_term]
  rfl

private theorem scan_form (f : Formula) (hf : f.depth=0) (r : List Token) :
    scan (form f ++ r)=outline f ++ scan r := by
  induction f generalizing r with
  | bot => rfl
  | eq a b => exact scan_atom true a b r
  | le a b => exact scan_atom false a b r
  | neg f ih =>
    change Item.copy .neg :: scan (form f ++ r)=_ :: _
    exact congrArg (Item.copy .neg :: ·) (ih hf r)
  | conj f g pf pg | disj f g pf pg =>
    change max f.depth g.depth=0 at hf
    simp [form,scan,readAt,classify,outline,List.append_assoc,pf (by omega),pg (by omega)]
  | ex i f ih => simp [Formula.depth] at hf

theorem catalog_source (f : Formula) (hf : f.depth=0) :
    catalog (source f)=.zero (term (.const 0))::outline f := by
  rw [catalog_scan]
  have z : readAt .zero (form f)=some (.zero (term (.const 0))) := by
    simp [readAt,classify,mapState,gather,inactive]
  change (readAt .zero (form f)).toList ++ scan (form f)=_
  rw [z]
  simpa only [Option.toList_some, List.singleton_append, List.append_nil, scan] using
    congrArg (Item.zero (term (.const 0)) :: ·) (scan_form f hf [])


def Item.probe : Item → Option (List Token)
  | .zero p | .test _ p => some p
  | _ => none

def probes (s : List Token) := (catalog s).filterMap Item.probe

private def anchor : Token → Bool
  | .zero | .atom _ => true
  | _ => false

def lens (f : A → Token) (x : A×Bool) : Token×Bool := (f x.1,x.2)

private def testMark (u : A → Token) (pred : Option Token → Bool) : Observe (A×Bool) Bool :=
  (atMark.comap (lens u)).map pred

private def forAnchors (u : A → Token) (p : Piece (A×Bool)) : Piece A :=
  (p.when (testMark u (fun t => t.any anchor))).each

private theorem flat_filter {A B C} (f : A → Option B) (g : B → List C) (xs : List A) :
    (xs.filterMap f).flatMap g=xs.flatMap (fun x => (f x).elim [] g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih,List.flatMap_cons]

private theorem by_rows (u : A → Token) (xs : List A) (g : Item → List Token) :
    (catalog (xs.map u)).flatMap g =
    (rows xs).flatMap (fun w => (item (w.map (lens u))).elim [] g) := by
  rw [catalog, ← rows_natural u, flat_filter, List.flatMap_map]
  rfl

private theorem forAnchors_out (u : A → Token) (p : Piece (A×Bool)) (xs : List A)
    (g : List Token → List Token)
    (h : ∀ w∈rows xs,(atMark.apply (w.map (lens u))).any anchor=true →
      p.out w=g (value (w.map (lens u)))) :
    (forAnchors u p).out xs=(probes (xs.map u)).flatMap g := by
  rw [probes,flat_filter,by_rows]
  apply List.flatMap_congr
  intro w hw
  change (if (testMark u (fun t => t.any anchor)).apply w then p.out w else [])=_
  simp only [testMark,Observe.map_apply,Observe.comap_apply,item]
  cases ht : atMark.apply (w.map (lens u)) with
  | none => rfl
  | some t =>
    cases t <;> first | rfl | simpa [ht,anchor,classify,Item.probe] using h w hw (by simp [ht,anchor])

private theorem forTokens_out (p : Piece (Token×Bool)) (xs : List Token)
    (g : List Token → List Token)
    (h : ∀ w∈rows xs,(atMark.apply (w.map (lens id))).any anchor=true →
      p.out w=g (value (w.map (lens id)))) :
    (forAnchors id p).out xs=(probes xs).flatMap g := by
  simpa only [List.map_id] using forAnchors_out id p xs g h

private def substTerm (ρ : ℕ → Piece A) : Term → Piece A
  | .var k => ρ k
  | .const q => .fixed (term (.const q))
  | .add a b => ((Piece.fixed [.add]).cat (substTerm ρ a)).cat (substTerm ρ b)
  | .mul a b => ((Piece.fixed [.mul]).cat (substTerm ρ a)).cat (substTerm ρ b)

private def substForm (ρ : ℕ → Piece A) : Formula → Piece A
  | .bot | .ex _ _ => .fixed [.bot]
  | .eq a b => Piece.seq [Piece.fixed [.atom true],substTerm ρ a,.fixed [.between],
      substTerm ρ b,.fixed [.endAtom]] id
  | .le a b => Piece.seq [Piece.fixed [.atom false],substTerm ρ a,.fixed [.between],
      substTerm ρ b,.fixed [.endAtom]] id
  | .neg f => (Piece.fixed [.neg]).cat (substForm ρ f)
  | .conj f g => ((Piece.fixed [.conj]).cat (substForm ρ f)).cat (substForm ρ g)
  | .disj f g => ((Piece.fixed [.disj]).cat (substForm ρ f)).cat (substForm ρ g)

private def termLex (ρ : ℕ → List Token) : Term → List Token
  | .var k => ρ k
  | .const q => term (.const q)
  | .add a b => .add::(termLex ρ a ++ termLex ρ b)
  | .mul a b => .mul::(termLex ρ a ++ termLex ρ b)

private def formLex (ρ : ℕ → List Token) : Formula → List Token
  | .bot | .ex _ _ => [.bot]
  | .eq a b => .atom true::termLex ρ a ++ .between::termLex ρ b ++ [.endAtom]
  | .le a b => .atom false::termLex ρ a ++ .between::termLex ρ b ++ [.endAtom]
  | .neg f => .neg::formLex ρ f
  | .conj f g => .conj::(formLex ρ f ++ formLex ρ g)
  | .disj f g => .disj::(formLex ρ f ++ formLex ρ g)

private theorem tm_out (p : ℕ → Piece A) (xs : List A) (t : Term) :
    (substTerm p t).out xs=termLex (fun k => (p k).out xs) t := by
  induction t <;> simp [substTerm,termLex,Piece.cat,Piece.fixed, *]

private theorem fm_out (p : ℕ → Piece A) (xs : List A) (f : Formula) :
    (substForm p f).out xs=formLex (fun k => (p k).out xs) f := by
  induction f <;> simp [substForm,formLex,seq_out,Piece.cat,Piece.fixed,tm_out, *]

private theorem tm_plug (ρ : ℕ → Term) (t : Term) :
    termLex (fun k => term (ρ k)) t=term (termPlug ρ t) := by
  induction t <;> simp [termLex,termPlug,term, *]

private theorem fm_plug (ρ : ℕ → Term) (f : Formula) :
    formLex (fun k => term (ρ k)) f=form (plug ρ f) := by
  induction f <;> simp [formLex,plug,form,tm_plug, *]

private def slotWith {α} (zero : α) (d k : ℕ) (v : Fin 3 → ℕ → α) :=
  if k<2 then zero else
    let lane := (k-2)/(d+1)
    let j := (k-2)%(d+1)
    if lane=0 then v 0 j else if lane=1 then v 1 j else if lane=2 then v 2 j else zero

private def slotWord (d : ℕ) (i : Fin 597) (p q r : List Token) (k : ℕ) :=
  slotWith (term (.const 0)) d k (fun l j => (![p,q,r] l).flatMap (replace i j))

private def slotPiece [Fintype A] (d : ℕ) (i : Fin 597) (p q r : A → Token×Bool) (k : ℕ) : Piece A :=
  slotWith (.fixed (term (.const 0))) d k (fun l j => readValue (![p,q,r] l) i j)

private theorem slot_out [Fintype A] (d : ℕ) (i : Fin 597) (p q r : A → Token×Bool) (xs : List A) (k : ℕ) :
    (slotPiece d i p q r k).out xs=slotWord d i (value (xs.map p)) (value (xs.map q)) (value (xs.map r)) k := by
  simp only [slotPiece,slotWord,slotWith]
  split <;> try rfl
  repeat' first | split | rfl | exact readValue_out _ _ _ _

private theorem slot_term (d : ℕ) (i : Fin 597) (p q r : Term) (k : ℕ) :
    slotWord d i (term p) (term q) (term r) k=term (slot d i.val p q r k) := by
  simp only [slotWord,slotWith,slot]
  split <;> try rfl
  repeat' first | split | rfl | exact replace_term _ _ _

private def emitAtom [Fintype A] (d : ℕ) (i : Fin 597) (p q r : A → Token×Bool)
    (a b : Fin (d+1)) (m : Mode) (eq : Bool) : Piece A :=
  substForm (slotPiece d i p q r) (template d a b m eq)

private def emitWord (d : ℕ) (i : Fin 597) (p q r : List Token)
    (a b : Fin (d+1)) (m : Mode) (eq : Bool) :=
  formLex (slotWord d i p q r) (template d a b m eq)

private theorem atom_out [Fintype A] (d : ℕ) (i : Fin 597) (p q r : A → Token×Bool)
    (a b : Fin (d+1)) (m : Mode) (eq : Bool) (xs : List A) :
    (emitAtom d i p q r a b m eq).out xs =
    emitWord d i (value (xs.map p)) (value (xs.map q)) (value (xs.map r)) a b m eq := by
  simp [emitAtom,emitWord,fm_out,slot_out]

private theorem atom_term (d : ℕ) (i : Fin 597) (p q r : Term) (a b : Fin (d+1)) (m : Mode) (eq : Bool) :
    emitWord d i (term p) (term q) (term r) a b m eq =
    form (atomAt ⟨m,p,q,a,b⟩ i.val eq r) := by
  have slots : slotWord d i (term p) (term q) (term r) =
      fun k => term (slot d i.val p q r k) := funext (slot_term d i p q r)
  rw [emitWord, atomAt, slots, fm_plug]

private def visit (d : ℕ) (i : Fin 597) (p q : List Token) (a b : Fin (d+1)) (m : Mode) : Item → List Token
  | .zero _ => []
  | .copy x => [x]
  | .test eq r => emitWord d i p q r a b m eq

private def body [Fintype A] (u : A → Token) (p q : A → Token×Bool)
    (d : ℕ) (i : Fin 597) (a b : Fin (d+1)) (m : Mode) : Piece A :=
  let peek := fun t => testMark u (· == some t)
  let cp := fun t => (Piece.fixed [t]).when (peek t)
  let atom := fun eq => (emitAtom d i (p ∘ Prod.fst) (q ∘ Prod.fst) (lens u) a b m eq).when (peek (.atom eq))
  (Piece.seq [cp .bot,cp .neg,cp .conj,cp .disj,atom true,atom false] id).each

private theorem body_out [Fintype A] (u : A → Token) (p q : A → Token×Bool)
    (d : ℕ) (i : Fin 597) (a b : Fin (d+1)) (m : Mode) (xs : List A) :
    (body u p q d i a b m).out xs=(catalog (xs.map u)).flatMap
      (visit d i (value (xs.map p)) (value (xs.map q)) a b m) := by
  rw [by_rows]
  apply List.flatMap_congr
  intro w hw
  have erase (v : A → Token×Bool) : w.map (v ∘ Prod.fst)=xs.map v := by
    rw [← List.map_map,row_erase hw]
  simp only [seq_out,List.flatMap_cons,List.flatMap_nil,id_eq,Piece.when,Piece.fixed,
    testMark,Observe.map_apply,Observe.comap_apply,atom_out,erase,item]
  cases h : atMark.apply (w.map (lens u)) with
  | none => rfl
  | some t =>
    cases t <;> simp [classify, visit]
    rename_i eq
    cases eq <;> simp

private def semantic (s : List Token) (d : ℕ) (i : Fin 597) :=
  modes.flatMap (fun m => (probes s).flatMap (fun p => (List.finRange (d+1)).flatMap (fun a =>
    (probes s).flatMap (fun q => (List.finRange (d+1)).flatMap (fun b =>
      Token.disj :: (catalog s).flatMap (visit d i p q a b m)))))) ++ [.bot]

@[no_expose] def projection (d : ℕ) (i : Fin 597) : Piece Token :=
  (Piece.seq modes (fun m => forAnchors id (Piece.seq (List.finRange (d+1)) (fun a =>
    forAnchors Prod.fst (Piece.seq (List.finRange (d+1)) (fun b =>
      (Piece.fixed [.disj]).cat (body (Prod.fst ∘ Prod.fst)
        (fun z => (z.1.1,z.1.2)) (fun z => (z.1.1,z.2)) d i a b m))))))).cat (.fixed [.bot])

private theorem projection_out (d : ℕ) (i : Fin 597) (xs : List Token) :
    (projection d i).out xs=semantic xs d i := by
  simp only [projection,semantic,Piece.cat,Piece.fixed,seq_out]
  congr 1
  apply List.flatMap_congr
  intro m _
  apply forTokens_out
  intro w hw _
  have normalized : w.map (lens id)=w := by change w.map id=w; simp
  rw [normalized,seq_out]
  apply List.flatMap_congr
  intro a _
  have er := row_erase hw
  have aux : (probes (w.map Prod.fst))=probes xs := by rw [er]
  rw [←aux]
  apply forAnchors_out
  intro v hv _
  rw [seq_out]
  apply List.flatMap_congr
  intro b _
  simp only [body_out,List.singleton_append]
  have un := row_erase hv
  have forget : v.map (Prod.fst ∘ Prod.fst)=xs := by rw [← List.map_map,un,er]
  have old : v.map (fun z => (z.1.1,z.1.2))=w := by simpa using un
  rw [forget, old]
  rfl

private theorem outline_terms (f : Formula) (hf : f.depth=0) :
    (outline f).filterMap Item.probe=(terms f).map term := by
  induction f with
  | bot | eq | le => rfl
  | neg _ ih => exact ih hf
  | conj f g a b | disj f g a b =>
    change max f.depth g.depth=0 at hf
    simp only [outline, terms, List.filterMap_cons, Item.probe, List.filterMap_append,
      List.map_append, a (by omega), b (by omega)]
  | ex _ _ _ => simp [Formula.depth] at hf

private theorem outline_at (d : ℕ) (i : Fin 597) (p q : Term) (a b : Fin (d+1)) (m : Mode)
    (f : Formula) (hf : f.depth=0) :
    (outline f).flatMap (visit d i (term p) (term q) a b m)=form (atSite ⟨m,p,q,a,b⟩ i.val f) := by
  induction f with
  | bot => rfl
  | eq _ _ | le _ _ => simp [outline,visit,atom_term,atSite]
  | neg _ ih => exact congrArg (Token.neg :: ·) (ih hf)
  | conj f g ha hb | disj f g ha hb =>
    change max f.depth g.depth=0 at hf
    simp [outline,visit,List.flatMap_append,form,atSite,ha (by omega),hb (by omega)]
  | ex _ _ _ => simp [Formula.depth] at hf

private theorem any_form (l : List B) (p : B → Formula) :
    form (anyF l p)=l.flatMap (fun b => Token.disj::form (p b)) ++ [.bot] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change Token.disj :: (form (p x) ++ form (anyF xs p)) = _
    rw [ih]; simp [List.flatMap_cons,List.append_assoc]

theorem projection_source (d : ℕ) (i : Fin 597) (f : Formula) (hf : f.depth=0) :
    (projection d i).out (source f)=form (project d i.val f) := by
  rw [projection_out,semantic,project,any_form]
  have prob : probes (source f)=((Term.const 0)::terms f).map term := by
    simp [probes,catalog_source f hf,Item.probe,outline_terms f hf]
  simp only [sites, tags, List.flatMap_assoc, List.flatMap_map, prob, catalog_source f hf]
  congr 1
  apply List.flatMap_congr
  intro m _
  apply List.flatMap_congr
  intro p _
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro q _
  apply List.flatMap_congr
  intro b _
  simp only [List.flatMap_cons, visit, List.nil_append, outline_at d i p q a b m f hf]

/-- Polynomial-clock transduction of one quantified coordinate. Source
terms are copied from marked comparisons, using fixed-size templates and
finite-state substitution at every arithmetic variable occurrence. -/
theorem project_body (d : ℕ) (i : Fin 597) (emit : NativeSyntax.Token → Word) :
    ∃ g : List NativeSyntax.Token → Word, Printable g ∧ ∀ f, f.depth=0 →
      g (source f)=(form (project d i.val f)).flatMap emit :=
  ⟨_,(projection d i).prints emit,fun f hf => congrArg (List.flatMap emit) (projection_source d i f hf)⟩

end IsohedralPolycube.ProjectionTape
