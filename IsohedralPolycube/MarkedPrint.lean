module

public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.TemplateAlgebra

@[expose] public section
noncomputable section
namespace IsohedralPolycube.MarkedPrint
open SymbolSweep TemplateProgram BlockLoops NativeSyntax

def marked (pre : List A) (x : A) (post : List A) :=
  pre.map (fun a => (a,false)) ++ (x,true) :: post.map (fun a => (a,false))

@[simp] theorem erase_mark (pre : List A) (x : A) (post : List A) :
    (marked pre x post).map Prod.fst = pre++x::post := by simp [marked,List.map_map,Function.comp_def]

theorem mark_commutes (f : A → B) (pre : List A) (x : A) (post : List A) :
    (marked pre x post).map (fun a => (f a.1,a.2)) =
    marked (pre.map f) (f x) (post.map f) := by simp [marked,List.map_map,Function.comp_def]

def atMark [Fintype A] : Observe (A×Bool) (Option A) :=
  ⟨Option A,inferInstance,none,fun (a,m) s => if m then some a else s,id⟩

@[simp] theorem selected [Fintype A] (pre : List A) (x : A) (post : List A) :
    atMark.apply (marked pre x post)=some x := by
  induction pre with
  | nil => rfl
  | cons a pre ih => exact ih

private def probe [Fintype Q] [Fintype A] (p : SymbolSweep.Program Q A) (q : Q) : Observe (A×Bool) Word := by
  classical
  exact ⟨Q → Option (Q×A),inferInstance,fun _ => none,fun (a,m) k s =>
    if m then some (s,a) else k ((p s a).1),
    fun k => (k q).elim [] fun (s,a) => (p s a).2⟩

private theorem probe_mark [Fintype Q] [Fintype A] (p : SymbolSweep.Program Q A) (q : Q)
    (pre : List A) (a : A) (post : List A) :
    (probe p q).apply (marked pre a post) = (p (pre.foldl (fun s x => (p s x).1) q) a).2 := by
  induction pre generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (p q x).1

private theorem probe_rows [Fintype Q] [Fintype A] (p : SymbolSweep.Program Q A) (q : Q)
    (pre xs : List A) : (rowsFrom pre xs).flatMap (probe p q).apply =
      eval p (pre.foldl (fun s x => (p s x).1) q) xs := by
  induction xs generalizing pre with
  | nil => simp only [rowsFrom, List.flatMap_nil, eval]
  | cons a xs ih =>
    rw [rowsFrom, List.flatMap_cons]
    change (probe p q).apply (marked pre a xs) ++ _ = _
    rw [probe_mark, ih, List.foldl_append]
    rfl

theorem printSweep [Fintype Q] [Fintype A] (p : SymbolSweep.Program Q A) (q : Q) :
    Printable (eval p q) := by
  have h := Printable.each (Printable.observe (probe p q))
  simpa only [rows,probe_rows,List.foldl_nil] using h

/-- The separating tape cells are supplied by the enclosing writer. -/
def wire (xs : List Token) := encode (xs.map some)

@[simp] theorem wire_nil : wire []=[] := rfl
@[simp] theorem wire_cat (x y : List Token) : wire (x++y)=wire x++wire y := by
  simp [wire,encode,List.flatMap_append]

structure Piece (A : Type) where
  out : List A → List Token
  prints : ∀ e : Token → Word, Printable (fun xs => (out xs).flatMap e)

def Piece.fixed (xs : List Token) : Piece A := ⟨fun _ => xs,fun _ => Printable.constant _⟩

def Piece.cat (x y : Piece A) : Piece A :=
  ⟨fun s => x.out s++y.out s,fun e => by
    simpa only [List.flatMap_append] using (x.prints e).append (y.prints e)⟩

def Piece.pull (f : B → A) (x : Piece A) : Piece B :=
  ⟨fun s => x.out (s.map f),fun e => (x.prints e).pull f⟩

def Piece.when (test : Observe A Bool) (x : Piece A) : Piece A :=
  ⟨fun s => if test.apply s then x.out s else [],fun e => by
    convert Printable.guard test (x.prints e) using 1
    funext s; cases test.apply s <;> rfl⟩

def Piece.each (x : Piece (A×Bool)) : Piece A :=
  ⟨fun s => (rows s).flatMap x.out,fun e => by
    have eq (zs : List (List (A×Bool))) :
        (zs.flatMap x.out).flatMap e=zs.flatMap (fun t => (x.out t).flatMap e) := by
      induction zs with
      | nil => rfl
      | cons z zs ih => simp [List.flatMap_cons,List.flatMap_append,ih]
    simpa only [eq] using Printable.each (x.prints e)⟩

def Piece.seq (xs : List B) (p : B → Piece A) := xs.foldr (fun b t => (p b).cat t) (.fixed [])

@[simp] theorem seq_out (xs : List B) (p : B → Piece A) (s : List A) :
    (Piece.seq xs p).out s=xs.flatMap (fun b => (p b).out s) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg ((p b).out s ++ ·) ih

def Piece.scan [Fintype Q] [Fintype A] (p : Q → A → Q×List Token) (q : Q) : Piece A :=
  ⟨SymbolSweep.mapState p q,fun e => by
    let f : SymbolSweep.Program Q A := fun q a => ((p q a).1,((p q a).2).flatMap e)
    have eq (s : Q) (xs : List A) : eval f s xs=(mapState p s xs).flatMap e := by
      induction xs generalizing s with
      | nil => rfl
      | cons x xs ih => simp [mapState,eval,f,ih,List.flatMap_append]
    rw [show (fun xs => (mapState p q xs).flatMap e) = eval f q from
      funext (fun xs => (eq q xs).symm)]
    exact printSweep f q⟩

/-- Carry a semantic label alongside every cell. Ordinary nested mark
loops enumerate those labels in exactly their input order. -/
theorem transfer {A B C E : Type} (p : List (A×Bool) → List C) (g : E → List C)
    (xs : List B) (view : B → A) (label : B → E)
    (ok : ∀ pre x post, xs=pre++x::post → p (marked (pre.map view) (view x) (post.map view))=g (label x)) :
    (rows (xs.map view)).flatMap p=xs.flatMap (fun x => g (label x)) := by
  have go (l r : List B) (h : xs=l++r) :
      (rowsFrom (l.map view) (r.map view)).flatMap p=r.flatMap (fun x => g (label x)) := by
    induction r generalizing l with
    | nil => simp only [List.map_nil, rowsFrom, List.flatMap_nil]
    | cons x r ih =>
      simp only [List.map_cons, rowsFrom, List.flatMap_cons]
      change p (marked (l.map view) (view x) (r.map view)) ++ _= _ ++ _
      rw [ok l x r h]
      congr 1
      simpa only [List.map_append,List.map_singleton] using
        ih (l++[x]) (by simpa [List.append_assoc] using h)
  exact go [] xs rfl

end IsohedralPolycube.MarkedPrint
