module

public import IsohedralPolycube.RankProjection
public import IsohedralPolycube.TemplateInput

@[expose] public section
namespace IsohedralPolycube.NativeSyntax

open Search

/-- Boundary tags distinguish complete operands of a comparison and a
complete quantified subtree even if their internal depth is unbounded. -/
inductive Token where
  | pad | zero | bot | atom (eq : Bool) | between | endAtom | neg | conj | disj
  | ex (i : Option (Fin 597)) | endEx
  | var (i : Option (Fin 597)) | rat | bit (b : Bool) | add | mul
  deriving Fintype, DecidableEq

def index (i : ℕ) : Option (Fin 597) := if h : i<597 then some ⟨i,h⟩ else none

def term : Term → List Token
  | .var i => [.var (index i)]
  | .const q => .rat :: (intCode q.num ++ natCode q.den).map .bit
  | .add a b => .add :: (term a ++ term b)
  | .mul a b => .mul :: (term a ++ term b)

def form : Formula → List Token
  | .bot => [.bot]
  | .eq a b => .atom true :: term a ++ .between :: term b ++ [.endAtom]
  | .le a b => .atom false :: term a ++ .between :: term b ++ [.endAtom]
  | .neg f => .neg :: form f
  | .conj f g => .conj :: (form f ++ form g)
  | .disj f g => .disj :: (form f ++ form g)
  | .ex i f => .ex (index i) :: form f ++ [.endEx]

def source (f : Formula) := Token.pad :: .zero :: form f

theorem long (f : Formula) : 2≤(source f).length := by simp [source]

def replace (i : Fin 597) (j : ℕ) (x : Token) : List Token :=
  if x=.var (some i) then term (.const (j:ℚ)) else [x]

@[simp] theorem index_same (i : Fin 597) : index i.val=some i := by simp [index,i.isLt]

theorem index_eq (k : ℕ) (i : Fin 597) : index k=some i ↔ k=i.val := by
  by_cases h : k<597
  · simp [index,h,Fin.ext_iff]
  · simp [index,h,show k≠i.val by have := i.isLt; omega]

theorem replace_term (i : Fin 597) (j : ℕ) (t : Term) :
    (term t).flatMap (replace i j) = term (Projection.RootTemplates.atInteger i.val j t) := by
  induction t with
  | var k =>
    by_cases e : k=i.val <;>
      simp [term,replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,
        e,index_eq,index_same]
  | const q =>
    simp [term,replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,
      List.flatMap_map,Function.comp_def]
  | add a b ha hb | mul a b ha hb =>
    simp only [term,List.flatMap_cons,List.flatMap_append,ha,hb]
    simp [replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,term]

end IsohedralPolycube.NativeSyntax
