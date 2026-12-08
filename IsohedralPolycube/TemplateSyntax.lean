module

public import IsohedralPolycube.TemplateInput

@[expose] public section

namespace IsohedralPolycube.TemplateSyntax

open Search TemplateProgram BlockLoops

structure TermP (A : Type) where
  tree : List A → Term
  prints : Printable (fun xs => termCode (tree xs))

structure FormP (A : Type) where
  tree : List A → Formula
  prints : Printable (fun xs => formulaCode (tree xs))

def TermP.fixed {A} (t : Term) : TermP A := ⟨fun _ => t,Printable.constant _⟩
def FormP.fixed {A} (f : Formula) : FormP A := ⟨fun _ => f,Printable.constant _⟩

def TermP.pull {A B} (f : A → B) (x : TermP B) : TermP A :=
  ⟨fun xs => x.tree (xs.map f),x.prints.pull f⟩

def FormP.pull {A B} (f : A → B) (x : FormP B) : FormP A :=
  ⟨fun xs => x.tree (xs.map f),x.prints.pull f⟩

def TermP.add {A} (x y : TermP A) : TermP A :=
  ⟨fun w => .add (x.tree w) (y.tree w),((Printable.constant [true,false]).append x.prints).append y.prints⟩

def TermP.mul {A} (x y : TermP A) : TermP A :=
  ⟨fun w => .mul (x.tree w) (y.tree w),((Printable.constant [true,true]).append x.prints).append y.prints⟩

def TermP.sub {A} (x y : TermP A) : TermP A :=
  x.add ((TermP.fixed (.const (-1))).mul y)

def FormP.eq {A} (x y : TermP A) : FormP A :=
  ⟨fun w => .eq (x.tree w) (y.tree w),((Printable.constant (natCode 1)).append x.prints).append y.prints⟩

def FormP.le {A} (x y : TermP A) : FormP A :=
  ⟨fun w => .le (x.tree w) (y.tree w),((Printable.constant (natCode 2)).append x.prints).append y.prints⟩

def FormP.neg {A} (x : FormP A) : FormP A :=
  ⟨fun w => .neg (x.tree w),(Printable.constant (natCode 3)).append x.prints⟩

def FormP.and {A} (x y : FormP A) : FormP A :=
  ⟨fun w => .conj (x.tree w) (y.tree w),((Printable.constant (natCode 4)).append x.prints).append y.prints⟩

def FormP.or {A} (x y : FormP A) : FormP A :=
  ⟨fun w => .disj (x.tree w) (y.tree w),((Printable.constant (natCode 5)).append x.prints).append y.prints⟩

def FormP.ex {A} (i : ℕ) (x : FormP A) : FormP A :=
  ⟨fun w => .ex i (x.tree w),(Printable.constant (natCode 6 ++ natCode i)).append x.prints⟩

def FormP.lt {A} (x y : TermP A) : FormP A := (FormP.le y x).neg
def FormP.imp {A} (x y : FormP A) : FormP A := x.neg.or y
def FormP.iff {A} (x y : FormP A) : FormP A := (x.imp y).and (y.imp x)

def FormP.allFixed {A B} (bs : List B) (p : B → FormP A) : FormP A :=
  bs.foldr (fun x f => (p x).and f) (.fixed (.neg .bot))

def FormP.anyFixed {A B} (bs : List B) (p : B → FormP A) : FormP A :=
  bs.foldr (fun x f => (p x).or f) (.fixed .bot)

def FormP.binds {A} (is : List ℕ) (f : FormP A) : FormP A := is.foldr FormP.ex f
def FormP.point {A} (n : ℕ) (f : FormP A) : FormP A := (FormP.binds ((List.range 3).map (n+·)) f.neg).neg

@[simp] theorem allFixed_tree {A B} (bs : List B) (p : B → FormP A) (w : List A) :
    (FormP.allFixed bs p).tree w = allF bs (fun b => (p b).tree w) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (Formula.conj ((p b).tree w)) ih

@[simp] theorem anyFixed_tree {A B} (bs : List B) (p : B → FormP A) (w : List A) :
    (FormP.anyFixed bs p).tree w = anyF bs (fun b => (p b).tree w) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (Formula.disj ((p b).tree w)) ih

@[simp] theorem binds_tree {A} (is : List ℕ) (f : FormP A) (w : List A) :
    (FormP.binds is f).tree w = is.foldr Formula.ex (f.tree w) := by
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg (Formula.ex i) ih

/-- Only marked positions satisfying a finite whole-block observation
participate in the right-associated conjunction, disjunction or sum. -/
def positions {A} (test : Observe (A×Bool) Bool) (xs : List A) :=
  (rows xs).filter test.apply

private theorem fold_print {A B} (test : Observe (A×Bool) Bool) (val : List (A×Bool) → B)
    (op : B → B → B) (z : B) (code : B → Word) (tag : Word)
    (prefix : ∀ a b, code (op a b) = tag ++ code a ++ code b)
    (print : Printable fun w => code (val w)) :
    Printable fun w => code ((positions test w).foldr (fun x t => op (val x) t) z) := by
  have fold (xs : List (List (A×Bool))) :
      code ((xs.filter test.apply).foldr (fun x t => op (val x) t) z) =
      xs.flatMap (fun x => if test.apply x then tag ++ code (val x) else []) ++ code z := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases eq : test.apply x <;> simp [eq,ih,List.flatMap_cons,prefix,List.append_assoc]
  have h := (Printable.each (Printable.guard test ((Printable.constant tag).append print))).append
    (Printable.constant (code z))
  simpa only [positions,fold] using h

def FormP.all {A} (t : Observe (A×Bool) Bool) (x : FormP (A×Bool)) : FormP A :=
  ⟨fun w => allF (positions t w) x.tree,fold_print t x.tree Formula.conj (.neg .bot)
    formulaCode (natCode 4) (fun _ _ => rfl) x.prints⟩

def FormP.any {A} (t : Observe (A×Bool) Bool) (x : FormP (A×Bool)) : FormP A :=
  ⟨fun w => anyF (positions t w) x.tree,fold_print t x.tree Formula.disj .bot
    formulaCode (natCode 5) (fun _ _ => rfl) x.prints⟩

def TermP.sum {A} (t : Observe (A×Bool) Bool) (x : TermP (A×Bool)) : TermP A :=
  ⟨fun w => (positions t w).foldr (fun v e => .add (x.tree v) e) (.const 0),
    fold_print t x.tree Term.add (.const 0) termCode [true,false] (fun _ _ => rfl) x.prints⟩

def FormP.choose {A} (t : Observe A Bool) (x y : FormP A) : FormP A :=
  ⟨fun w => if t.apply w then x.tree w else y.tree w,by
    have a := Printable.guard t x.prints
    have b := Printable.guard (t.map (!·)) y.prints
    obtain ⟨n,p,h⟩ := a.append b
    exact ⟨n,p,fun xs hx => by cases eq : t.apply xs <;> simpa [eq] using h xs hx⟩⟩

def TermP.choose {A} (t : Observe A Bool) (x y : TermP A) : TermP A :=
  ⟨fun w => if t.apply w then x.tree w else y.tree w,by
    have a := Printable.guard t x.prints
    have b := Printable.guard (t.map (!·)) y.prints
    obtain ⟨n,p,h⟩ := a.append b
    exact ⟨n,p,fun xs hx => by cases eq : t.apply xs <;> simpa [eq] using h xs hx⟩⟩

end IsohedralPolycube.TemplateSyntax
