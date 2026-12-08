module

public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.ProjectionVariables

@[expose] public section
noncomputable section
namespace IsohedralPolycube.NativeFrames
open Search Search.Projection.RootTemplates NativeSyntax SymbolSweep BlockLoops

inductive Chunk where
  | literal (token : Token)
  | binder (i : ℕ) (body : Formula)

def Chunk.payload : Chunk → List Token
  | .literal t => [.pad,.pad,t]
  | .binder i f => .ex (index i) :: .zero :: form f

theorem Chunk.long (b : Chunk) : 2≤b.payload.length := by cases b <;> simp [Chunk.payload]

def chunks : Formula → List Chunk
  | .bot => [.literal .bot]
  | .eq a b => (form (.eq a b)).map .literal
  | .le a b => (form (.le a b)).map .literal
  | .neg a => .literal .neg :: chunks a
  | .conj a b => .literal .conj :: chunks a ++ chunks b
  | .disj a b => .literal .disj :: chunks a ++ chunks b
  | .ex i a => if a.depth=0 then [.binder i a] else
      .literal (.ex (index i)) :: chunks a ++ [.literal .endEx]

/-- Only the next quantifier delimiter matters. At an opening delimiter,
a closing delimiter to its right identifies an innermost quantified body. -/
private def next : Token → Bool → Bool
  | .ex _,_ => false
  | .endEx,_ => true
  | _,s => s

def ordinary : Token → Bool
  | .ex _ | .endEx => false
  | _ => true

private theorem term_plain (a : Term) : ∀ x∈term a, ordinary x=true := by
  induction a <;> simp [term,ordinary,List.mem_append,List.mem_map,*] <;> aesop

theorem plain_form (f : Formula) (h : f.depth=0) : ∀ x∈form f, ordinary x=true := by
  induction f with
  | bot => simp [form,ordinary]
  | eq a b | le a b =>
    have a' := term_plain a
    have b' := term_plain b
    simp [form,ordinary,List.mem_append] <;> aesop
  | neg a ih => simpa [form,ordinary] using ih h
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at h
    have aa := ha (by omega)
    have bb := hb (by omega)
    simp [form,ordinary,List.mem_append] <;> aesop
  | ex i a ih => simp [Formula.depth] at h

private theorem ordinary_fold (xs : List Token) (h : ∀ x∈xs, ordinary x=true) (r : Bool) :
    xs.foldr next r=r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    rw [List.foldr_cons,ih (fun y hy => h y (.tail _ hy))]
    cases x <;> simp_all [ordinary,next]

private theorem form_fold (f : Formula) (r : Bool) :
    (form f).foldr next r = if f.depth=0 then r else false := by
  induction f generalizing r with
  | bot => rfl
  | eq a b =>
    simpa [Formula.depth] using ordinary_fold _ (plain_form (.eq a b) rfl) r
  | le a b =>
    simpa [Formula.depth] using ordinary_fold _ (plain_form (.le a b) rfl) r
  | ex i a ih => simp [form,Formula.depth,next]
  | neg a ih => simpa [form,next,Formula.depth] using ih r
  | conj a b ha hb | disj a b ha hb =>
    simp only [form,List.foldr_cons,List.foldr_append,next,ha,hb,Formula.depth]
    by_cases za : a.depth=0 <;> by_cases zb : b.depth=0 <;> simp_all

private def lit (t : Token) := encode (frame (Chunk.literal t).payload)

private def step : SymbolSweep.Program Bool (Token×Bool)
  | false,(.ex i,true) => (true,encode [none,some (.ex i),some .zero])
  | true,(.endEx,_) => (false,[])
  | true,(x,_) => (true,glyph (some x))
  | false,(x,_) => (false,lit x)

private def scan (b : Bool) (xs : List Token) := eval step b (suffixes next false xs)

private theorem scan_cons (b : Bool) (x : Token) (xs : List Token) :
    scan b (x::xs)=(step b (x,xs.foldr next false)).2 ++
      scan (step b (x,xs.foldr next false)).1 xs := rfl

private theorem plain_scan (b : Bool) (xs r : List Token) (h : ∀ x∈xs, ordinary x=true) :
    scan b (xs++r)=xs.flatMap (fun x => if b then glyph (some x) else lit x) ++ scan b r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (.head _)
    have rest := ih (fun y hy => h y (.tail _ hy))
    simp only [List.cons_append,scan_cons,List.flatMap_cons,List.append_assoc]
    cases b <;> cases x <;> simp_all [ordinary,step]

def chunkCode (b : Chunk) := encode (frame b.payload)

private theorem plain_render (ls : List Token) :
    (ls.map Chunk.literal).flatMap chunkCode=ls.flatMap lit := by simp [List.flatMap_map,Function.comp_def,lit,chunkCode]

theorem split_form (f : Formula) (r : List Token) :
    scan false (form f++r)=(chunks f).flatMap chunkCode ++ scan false r := by
  induction f generalizing r with
  | bot => simp [form,chunks,scan_cons,step,chunkCode,lit]
  | eq a b | le a b =>
    rw [plain_scan _ _ _ (plain_form _ rfl)]
    simp [chunks,plain_render]
  | neg a ih =>
    simp [form,chunks,scan_cons,step,lit,List.append_assoc,ih]
  | conj a b ha hb | disj a b ha hb =>
    simp [form,chunks,scan_cons,step,lit,List.flatMap_append,List.append_assoc,ha,hb]
  | ex i a ih =>
    by_cases z : a.depth=0
    · simp only [form,List.cons_append,List.append_assoc,List.singleton_append,scan_cons,
        List.foldr_append,form_fold,if_pos z,List.foldr_cons,next,step]
      rw [plain_scan _ _ _ (plain_form _ z)]
      simp [chunks,z,scan_cons,step,chunkCode,Chunk.payload,frame,encode,List.flatMap_map,
        Function.comp_def,List.flatMap_append,List.append_assoc]
    · simp [form,chunks,z,scan_cons,form_fold,step,next,lit,List.append_assoc,List.foldr_append,ih]

theorem splitter : PolynomialWriter (fun f : Formula => encode (form f))
    (fun f => encode (frames ((chunks f).map Chunk.payload))) := by
  obtain ⟨m,C,k,run⟩ := bidirectional_writer next false step false
  refine ⟨m,C,k,fun f => ?_⟩
  have sp := split_form f []
  have e : eval step false (suffixes next false (form f))=encode (frames ((chunks f).map Chunk.payload)) := by
    simpa [scan,eval,suffixes,chunkCode,frames,encode,List.flatMap_assoc,List.flatMap_map,Function.comp_def] using sp
  simpa only [e] using run (form f)

end IsohedralPolycube.NativeFrames
