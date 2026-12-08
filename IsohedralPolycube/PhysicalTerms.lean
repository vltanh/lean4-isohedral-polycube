module
public import IsohedralPolycube.ObservedFields
public import IsohedralPolycube.CarryTape
@[expose] public section
namespace IsohedralPolycube.PhysicalTerms
open TemplateInput PhysicalSource TemplateProgram TemplateSyntax BlockLoops Search

def zip {A B C D} (f : Observe A B) (g : Observe A C) (h : B → C → D) : Observe A D :=
  ⟨f.State × g.State,inferInstance,(f.init,g.init),fun a s => (f.move a s.1,g.move a s.2),
    fun s => h (f.read s.1) (g.read s.2)⟩

theorem zip_apply {A B C D} (f : Observe A B) (g : Observe A C) (h : B → C → D) (xs : List A) :
    (zip f g h).apply xs = h (f.apply xs) (g.apply xs) := by
  have z : xs.foldr (zip f g h).move (f.init,g.init) =
      (xs.foldr f.move f.init,xs.foldr g.move g.init) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.foldr_cons,ih]; rfl
  exact congrArg (fun v => h (f.read v.1) (g.read v.2)) z

def any {A} (p : A → Bool) : Observe A Bool := ⟨Bool,inferInstance,false,fun a s => p a||s,id⟩
def row : Cell → Bool | .data .row => true | _ => false
def shift : Cell → Bool | .negative | .origin | .positive => true | _ => false
def leftMark : Cell → Bool | .negative => true | _ => false
def zeroMark : Cell → Bool | .origin => true | _ => false
def picked {A} (f : A → Bool) : Observe (A×Bool) Bool := any (fun p => p.2 && f p.1)
def precedes {A} (first last : A → Bool) : Observe A Bool :=
  ⟨Bool×Bool,inferInstance,(false,false),fun a s => (last a||s.1,s.2||(first a&&s.1)),Prod.snd⟩

/-- The right-to-left scan clears its pending flag at every row token. -/
def withinRow {A} (read : A → Cell) (which qual : A → Bool) : Observe A Bool :=
  ⟨Bool×Bool,inferInstance,(false,false),fun a s =>
    if row (read a) then (false,s.2 || (which a && s.1)) else (qual a||s.1,s.2),Prod.snd⟩
def axisBit (j : Axis) (b : Bool) : Cell → Bool
  | .data (.digit k v) => k==j && v==b
  | _ => false
def negativeSign (j : Axis) : Cell → Bool
  | .data (.sign k v) => k==j && v
  | _ => false

def horner : Word → Term
  | [] => .const 0
  | b::bs => .add (.const (if b then 1 else 0)) (.mul (.const 2) (horner bs))
private def prefix (b : Bool) :=
  [true,false] ++ termCode (.const (if b then 1 else 0)) ++ [true,true] ++ termCode (.const 2)
private theorem horner_code (w : Word) :
    termCode (horner w) = w.flatMap prefix ++ termCode (.const 0) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [horner,termCode,prefix,List.flatMap_cons,ih,List.append_assoc]

def magnitude {A} (pick : Observe (A×Bool) (Option Bool)) : TermP A :=
  ⟨fun w => horner ((rows w).filterMap pick.apply),by
    let out := pick.map (fun o => o.toList.flatMap prefix)
    have emit := (Printable.each (Printable.observe out)).append (Printable.constant (termCode (.const 0)))
    have flat (xs : List (List (A×Bool))) :
        (xs.filterMap pick.apply).flatMap prefix = xs.flatMap out.apply := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases eq : pick.apply x <;> simp [out,List.flatMap_cons,eq,ih]
    simpa only [horner_code,flat] using emit⟩

def coordinate {A} (read : A → Cell) (which : A → Bool) (j : Axis) : TermP A :=
  let pick := ObservedFields.sampled (ObservedFields.active read which)
    (fun s a => ObservedFields.digit j s (read a)) false
  let mag := magnitude pick
  TermP.choose (ObservedFields.sign read which j)
    ((TermP.fixed (.const (-1))).mul mag) mag

def tally {A} (g : Observe (A×Bool) Bool) : TermP A := TermP.sum g (.fixed (.const 1))
def count {A} (read : A → Cell) := tally (picked (row ∘ read))
def displacement {A} (read : A → Cell) (index : A → Bool) : TermP A :=
  let earlier := precedes (fun p : A×Bool => p.2 && shift (read p.1)) (index ∘ Prod.fst)
  (tally earlier).sub (tally (picked (leftMark ∘ read)))
def sumCoordinates {A} (read : A → Cell) (j : Axis) : TermP A :=
  TermP.sum (picked (row ∘ read)) (coordinate (read ∘ Prod.fst) Prod.snd j)

theorem horner_value (v : ℕ → ℝ) (w : Word) : (horner w).val v = (CarryTape.value w : ℝ) := by
  induction w with
  | nil => norm_num [horner,CarryTape.value,Term.val]
  | cons b w ih => cases b <;> simp [horner,CarryTape.value,CarryTape.digit,Term.val,ih]

theorem horner_bounds (w : Word) : (horner w).maxVar = 0 ∧ (horner w).degree = 0 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => simp [horner,Term.maxVar,Term.degree,ih]

end IsohedralPolycube.PhysicalTerms
