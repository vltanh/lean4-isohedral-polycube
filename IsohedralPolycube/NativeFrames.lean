module

public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.ProjectionVariables
public import IsohedralPolycube.SymbolSweep
public import IsohedralPolycube.TapeFraming

@[expose] public section
noncomputable section
set_option maxRecDepth 2048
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
  induction a with
  | var i =>
    intro x hx
    rw [term, List.mem_singleton] at hx
    subst x
    rfl
  | const q =>
    intro x hx
    rw [term, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      rfl
  | add a b ha hb | mul a b ha hb =>
    intro x hx
    rw [term, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · exact ha x hx
    · exact hb x hx

theorem plain_form (f : Formula) (h : f.depth=0) : ∀ x∈form f, ordinary x=true := by
  induction f with
  | bot =>
    intro x hx
    rw [form, List.mem_singleton] at hx
    subst x
    rfl
  | eq a b | le a b =>
    intro x hx
    simp only [form, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | ha) | (rfl | hb)) | rfl
    · rfl
    · exact term_plain a x ha
    · rfl
    · exact term_plain b x hb
    · rfl
  | neg a ih =>
    intro x hx
    rw [form, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih h x hx
  | conj a b ha hb | disj a b ha hb =>
    change max a.depth b.depth=0 at h
    intro x hx
    rw [form, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · exact ha (by omega) x hx
    · exact hb (by omega) x hx
  | ex i a ih => simp only [Formula.depth, Nat.add_one_ne_zero] at h

private theorem ordinary_fold (xs : List Token) (h : ∀ x∈xs, ordinary x=true) (r : Bool) :
    xs.foldr next r=r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    rw [List.foldr_cons,ih (fun y hy => h y (.tail _ hy))]
    cases x <;> first | rfl | cases hx

private theorem form_fold (f : Formula) (r : Bool) :
    (form f).foldr next r = if f.depth=0 then r else false := by
  induction f generalizing r with
  | bot => rfl
  | eq a b =>
    simpa only [Formula.depth, ite_true] using ordinary_fold _ (plain_form (.eq a b) rfl) r
  | le a b =>
    simpa only [Formula.depth, ite_true] using ordinary_fold _ (plain_form (.le a b) rfl) r
  | ex i a ih =>
    change false = (if a.depth + 1 = 0 then r else false)
    rw [ite_eq_right (Nat.add_one_ne_zero _)]
  | neg a ih => exact ih r
  | conj a b ha hb | disj a b ha hb =>
    change (form a ++ form b).foldr next r = (if max a.depth b.depth = 0 then r else false)
    rw [List.foldr_append, ha, hb]
    by_cases za : a.depth = 0 <;> by_cases zb : b.depth = 0 <;>
      simp only [Nat.max_eq_zero_iff, za, zb, and_true, and_false, ite_true, ite_false]

private def lit (t : Token) := encode (frame (Chunk.literal t).payload)

private def step : SymbolSweep.Program Bool (Token×Bool)
  | false,(.ex i,true) => (true,encode [none,some (Token.ex i),some Token.zero])
  | true,(.endEx,_) => (false,[])
  | true,(x,_) => (true,glyph (some x))
  | false,(x,_) => (false,lit x)

private def scan (b : Bool) (xs : List Token) := eval step b (suffixes next false xs)

private theorem scan_cons (b : Bool) (x : Token) (xs : List Token) :
    scan b (x::xs)=(step b (x,xs.foldr next false)).2 ++
      scan (step b (x,xs.foldr next false)).1 xs := rfl

private theorem step_plain (b : Bool) (x : Token) (flag : Bool) (h : ordinary x = true) :
    step b (x, flag) = (b, if b then glyph (some x) else lit x) := by
  cases b <;> cases x <;> first | rfl | cases h

private theorem plain_scan (b : Bool) (xs r : List Token) (h : ∀ x∈xs, ordinary x=true) :
    scan b (xs++r)=xs.flatMap (fun x => if b then glyph (some x) else lit x) ++ scan b r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (.head _)
    have rest := ih (fun y hy => h y (.tail _ hy))
    rw [List.cons_append, scan_cons, step_plain b x _ one]
    simpa only [List.flatMap_cons, List.append_assoc] using
      congrArg ((if b then glyph (some x) else lit x) ++ ·) rest

def chunkCode (b : Chunk) := encode (frame b.payload)

private theorem plain_render (ls : List Token) :
    (ls.map Chunk.literal).flatMap chunkCode=ls.flatMap lit := by
  rw [List.flatMap_map]
  rfl

private theorem split_form (f : Formula) (r : List Token) :
    scan false (form f++r)=(chunks f).flatMap chunkCode ++ scan false r := by
  induction f generalizing r with
  | bot => simp [form,chunks,scan_cons,step,chunkCode,lit]
  | eq a b | le a b =>
    rw [plain_scan _ _ _ (plain_form _ rfl)]
    simp [chunks,plain_render]
  | neg a ih =>
    simp only [form, chunks, List.cons_append, scan_cons, step, List.flatMap_cons, ih,
      List.append_assoc]
    rfl
  | conj a b ha hb | disj a b ha hb =>
    simp only [form, chunks, List.cons_append, List.append_assoc, scan_cons, step,
      List.flatMap_cons, List.flatMap_append, ha, hb]
    rfl
  | ex i a ih =>
    have look : (form a ++ Token.endEx :: r).foldr next false =
        (if a.depth = 0 then true else false) := by
      rw [List.foldr_append, List.foldr_cons]
      exact form_fold a true
    simp only [form, List.cons_append, List.append_assoc, List.nil_append]
    rw [scan_cons, look]
    by_cases z : a.depth=0
    · rw [ite_eq_left z]
      let prefixCode := [none, some (Token.ex (index i)), some Token.zero]
      change encode prefixCode ++ scan true (form a ++ Token.endEx :: r) = _
      have stop : scan true (Token.endEx :: r) = scan false r := by
        rw [scan_cons]
        rfl
      have one : chunkCode (.binder i a) = encode prefixCode ++
          (form a).flatMap (fun x => glyph (some x)) := by
        change encode (prefixCode ++ (form a).map some) = _
        simp only [encode, List.flatMap_append, List.flatMap_map]
      rw [plain_scan true _ _ (plain_form _ z), stop, chunks, ite_eq_left z]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one, List.append_assoc, ite_true]
    · rw [ite_eq_right z]
      change lit (Token.ex (index i)) ++ scan false (form a ++ Token.endEx :: r) = _
      have stop : scan false (Token.endEx :: r) = lit Token.endEx ++ scan false r := by
        rw [scan_cons]
        rfl
      rw [ih, stop, chunks, ite_eq_right z]
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      rfl

theorem splitter : PolynomialWriter (fun f : Formula => encode (form f))
    (fun f => encode (frames ((chunks f).map Chunk.payload))) := by
  obtain ⟨m,C,k,run⟩ := bidirectional_writer next false step false
  refine ⟨m,C,k,fun f => ?_⟩
  have sp := split_form f []
  have e : eval step false (suffixes next false (form f))=encode (frames ((chunks f).map Chunk.payload)) := by
    have output : encode (frames ((chunks f).map Chunk.payload)) = (chunks f).flatMap chunkCode := by
      simp only [frames, encode, List.flatMap_assoc, List.flatMap_map]
      rfl
    rw [output]
    have empty : scan false [] = [] := rfl
    rw [List.append_nil, empty, List.append_nil] at sp
    exact sp
  simpa only [e] using run (form f)

end IsohedralPolycube.NativeFrames
