module

public import IsohedralPolycube.NativeFrames
public import IsohedralPolycube.ProjectionTape

@[expose] public section
noncomputable section
namespace IsohedralPolycube.NativePass
open Search Search.Projection.RootTemplates NativeSyntax NativeFrames TemplateProgram SymbolSweep BlockLoops

abbrev Scoped := {f : Formula // f.maxVar≤596}

private def classify : Observe Token (Option (Fin 597)) :=
  ⟨Option (Fin 597),inferInstance,none,fun x _ => match x with | .ex i => i | _ => none,id⟩

private def passthrough : Observe Token Word :=
  ⟨Option Token,inferInstance,none,fun x r => r.or (some x),fun r => r.elim [] glyph⟩

private def normalize : Token → Token
  | .ex _ => .pad
  | x => x

private theorem plain_map (f : Formula) (hf : f.depth=0) : (form f).map normalize=form f := by
  have fixed (xs : List Token) (h : ∀ x∈xs, ordinary x=true) : xs.map normalize=xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x (.head _)
      have tail := ih (fun y hy => h y (.tail _ hy))
      have norm : normalize x = x := by
        cases x <;> first | rfl | cases hx
      rw [List.map_cons, norm, tail]
  exact fixed _ (plain_form f hf)

private def ChunkResult (d : ℕ) : Chunk → Word
  | .literal t => glyph t
  | .binder i f => encode (form (project d i f))

private theorem read_chunks (d : ℕ) (f : Formula) :
    (chunks f).flatMap (ChunkResult d)=encode (form (Projection.RootTemplates.pass d f)) := by
  induction f with
  | bot => rfl
  | eq a b | le a b =>
    simp only [chunks, Projection.RootTemplates.pass, encode, List.flatMap_map]
    rfl
  | neg a ih =>
    simp only [chunks, Projection.RootTemplates.pass, form, encode, List.flatMap_cons, ChunkResult] at *
    rw [ih]
  | conj a b ha hb | disj a b ha hb =>
    simp only [chunks, Projection.RootTemplates.pass, form, ChunkResult, List.cons_append,
      List.flatMap_cons, List.flatMap_append, encode] at *
    rw [ha, hb]
  | ex i a ih =>
    by_cases e : a.depth = 0
    · simp only [chunks, Projection.RootTemplates.pass, ite_eq_left e, ChunkResult, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    · simp only [chunks, Projection.RootTemplates.pass, ite_eq_right e, form, List.cons_append,
        List.flatMap_cons, List.flatMap_append, ChunkResult, encode, List.flatMap_nil] at *
      rw [ih]

private theorem chunk_bounds {f : Formula} {i : ℕ} {b : Formula} (h : Chunk.binder i b∈chunks f) :
    i≤f.maxVar ∧ b.depth=0 := by
  induction f with
  | bot | eq | le => simp [chunks] at h
  | neg a ih => exact ih (by simpa [chunks] using h)
  | conj a b ha hb | disj a b ha hb =>
    simp only [chunks, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with h|h|h
    · cases h
    · obtain ⟨u,v⟩ := ha h; exact ⟨u.trans (le_max_left _ _),v⟩
    · obtain ⟨u,v⟩ := hb h; exact ⟨u.trans (le_max_right _ _),v⟩
  | ex j a ih =>
    by_cases e : a.depth=0
    · simp [chunks,e] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨le_max_left _ _,e⟩
    · have inside : Chunk.binder i b∈chunks a := by simpa [chunks,e] using h
      obtain ⟨u,v⟩ := ih inside
      exact ⟨u.trans (le_max_right _ _),v⟩

/-- Every innermost binder is expanded on its own framed block. Outer
syntax, including negation and unmatched outer delimiters, is copied. -/
theorem pass_writer (d : ℕ) :
    PolynomialWriter (fun f : Scoped => encode (form f.val))
      (fun f => encode (form (Projection.RootTemplates.pass d f.val))) := by
  classical
  choose printer print spec using fun i : Fin 597 => ProjectionTape.project_body d i glyph
  let branch : Option (Fin 597) → List Token → Word
    | none => passthrough.apply
    | some i => fun xs => printer i (xs.map normalize)
  have branches : ∀ k, Printable (branch k) := fun
    | none => Printable.observe passthrough
    | some i => Printable.pull normalize (print i)
  obtain ⟨n,p,prog⟩ := Printable.chooseFinite classify branch branches
  have one (f : Scoped) (b : Chunk) (hb : b∈chunks f.val) :
      p.run b.payload=ChunkResult d b := by
    rw [prog _ b.long]
    cases b with
    | literal t => rfl
    | binder j t =>
      obtain ⟨small,flat⟩ := chunk_bounds hb
      let i : Fin 597 := ⟨j,by have := f.property; omega⟩
      have ix : index j=some i := index_same i
      change branch (classify.apply (.ex (index j) :: .zero :: form t)) _ = _
      rw [ix]
      change printer i ((.ex (some i) :: .zero :: form t).map normalize)=_
      simpa only [List.map_cons,normalize,plain_map t flat,source,ChunkResult,encode] using spec i t flat
  apply (splitter.pull (fun f : Scoped => f.val)).comp
  obtain ⟨m,C,k,run⟩ := program_blocks_writer p
  refine ⟨m,C,k,fun f => ?_⟩
  have output : ((chunks f.val).map Chunk.payload).flatMap p.run =
      encode (form (Projection.RootTemplates.pass d f.val)) := by
    rw [List.flatMap_map,← read_chunks]
    exact List.flatMap_congr (fun b hb => one f b hb)
  simpa only [output] using run ((chunks f.val).map Chunk.payload)

theorem eliminate_writer (h d : ℕ) :
    PolynomialWriter (fun f : Scoped => encode (form f.val))
      (fun f => encode (form (eliminateBounded h d f.val))) := by
  induction h generalizing d with
  | zero => simpa [eliminateBounded] using (TapeFraming.prefix_writer []).pull (fun f : Scoped => encode (form f.val))
  | succ h ih =>
    let next (f : Scoped) : Scoped :=
      ⟨Projection.RootTemplates.pass d f.val, (pass_vars d f.val).trans f.property⟩
    exact (pass_writer d).comp ((ih (nextDegree d)).pull next)

end IsohedralPolycube.NativePass
