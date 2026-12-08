module

public import IsohedralPolycube.SpatialSemantics

@[expose] public section

noncomputable section

namespace IsohedralPolycube
open Search

/-- Renumber the representatives of a lattice orbit by a permutation. -/
def Frame.reindex {q : ℕ} (F : Frame q) (e : Equiv.Perm (Fin q)) : Frame q where
  basis := F.basis
  move := fun i => F.move (e i)
  base := e.symm F.base
  base_move := by simp [F.base_move]

/-- Decode only matrices from the matrix tests. The resulting frame has the
stated numerical bounds and its rotations act by integral lattice automorphisms. -/
def MatrixDecoding : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ (q : ℕ), 0 < q → ∀ v : ℕ → ℝ, MatrixTests s q v →
    ∃ F : Frame q, FrameCoordinates F v ∧
      (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2 ∧
      (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (10 : ℝ)^2 ∧
      (∀ i, ‖F.move i 0‖ ≤ 2000*(P.cells.card : ℝ)) ∧
      ∀ i : Fin q, ∃ a : Z3 ≃+ Z3,
        ∀ x z, F.move i (x + F.shift z) = F.move i x + F.shift (a z)

/-- Encode the matrices of a crystal, after renumbering representatives, into
the finite prefix of coefficient variables. Only the matrix tests are required. -/
def MatrixEncoding : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ C : Crystal P, ∃ (e : Equiv.Perm (Fin C.q)) (w : ℕ → ℝ),
      (∀ k, pointStart C.q ≤ k → w k = 0) ∧ MatrixTests s C.q w ∧
        FrameCoordinates (C.f.reindex e) w

private theorem has_interior (P : Polycube) : (interior (shape P.cells)).Nonempty := by
  obtain ⟨z,hz⟩ := P.nonempty
  let x := zvec z - centre P.cells
  have h : x ∈ openVoxels P.cells := by
    refine ⟨z,hz,?_⟩
    intro k
    change |((z k : ℝ)-(centre P.cells) k)+(centre P.cells) k-(z k : ℝ)| < 1/2
    rw [sub_add_cancel, sub_self, abs_zero]
    norm_num
  exact ⟨x, interior_maximal (openVoxels_subset_shape P.cells) (isOpen_openVoxels P.cells) h⟩

private theorem action_of_images {q : ℕ} (F : Frame q) (P : Polycube)
    (lin : ∀ i : Fin q, ∃ a : Z3 ≃+ Z3, ∀ x z, F.move i (x + F.shift z) = F.move i x + F.shift (a z))
    (pack : ∀ t u, t ≠ u → Disjoint (interior (F.tile (shape P.cells) t)) (interior (F.tile (shape P.cells) u)))
    (images : ∀ i : Fin q, ∃ σ : Equiv.Perm (Fin q), ∀ j : Fin q, ∃ z : Z3,
      F.move i '' F.rep (shape P.cells) j = F.tile (shape P.cells) (σ j,z)) :
    Nonempty (F.ActionTable (shape P.cells)) := by
  classical
  choose a ha using lin
  choose σ z hz using images
  have baseRep : F.rep (shape P.cells) F.base = shape P.cells := by simp [Frame.rep,F.base_move]
  have base (i : Fin q) : (σ i F.base,z i F.base) = (i,(0 : Z3)) := by
    have htile : F.tile (shape P.cells) (i,0) = F.rep (shape P.cells) i := by simp [Frame.tile]
    have eqtiles : F.tile (shape P.cells) (σ i F.base,z i F.base) = F.tile (shape P.cells) (i,0) := by
      rw [← hz i F.base, baseRep, htile]
      <;> rfl
    by_contra h
    have hd := pack _ _ h
    rw [eqtiles, htile] at hd
    have hnon := (has_interior P).image (F.move i)
    rw [(F.move i).toHomeomorph.image_interior] at hnon
    obtain ⟨x,hx⟩ := hnon
    exact Set.disjoint_left.mp hd hx hx
  exact ⟨⟨σ,a,z,fun i => congrArg Prod.fst (base i),fun i => congrArg Prod.snd (base i),ha,hz⟩⟩

/-- Decode a branch while retaining its numerical matrix assignment and
normalization constants, as well as the complete geometry of its orbit. -/
theorem decodeBranchWitness (decode : MatrixDecoding) (P : Polycube) (s : List Z3)
    (hs : s.Nodup) (hc : s.toFinset = P.cells) (q : ℕ) (hq : 0 < q)
    (sat : (Search.branch s q).TrueAt (fun _ => 0)) :
    ∃ (v : ℕ → ℝ) (F : Frame q), MatrixTests s q v ∧ FrameCoordinates F v ∧
      Nonempty (F.ActionTable (shape P.cells)) ∧
      (∀ x, ∃ t, x ∈ F.tile (shape P.cells) t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile (shape P.cells) t)) (interior (F.tile (shape P.cells) u))) ∧
      (∑ j : Axis, ‖F.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2 ∧
      (∑ j : Axis, ‖F.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (10 : ℝ)^2 ∧
      ∀ i, ‖F.move i 0‖ ≤ 2000*(P.cells.card : ℝ) := by
  obtain ⟨v,_,hm,hcover,hpack,hact⟩ := (branch_parts s q _).1 sat
  obtain ⟨F,coords,bnorm,inorm,mnorm,lin⟩ := decode P s hs hc q hq v hm
  have bounds := F.bounds_of_frobenius P bnorm inorm mnorm
  have hcard : s.length = P.cells.card := (card_eq_length s hs).symm.trans (congrArg Finset.card hc)
  have hsbound : F.Bounds (shape s.toFinset) s.length := by rwa [hc,hcard]
  have G := (spatialTests_iff_global F v coords s hs hsbound).1 ⟨hcover,hpack⟩
  rw [hc] at G
  have action := (actionTest_iff_images F v coords s hs _).1 hact
  rw [hc] at action
  have images (i : Fin q) : ∃ σ : Equiv.Perm (Fin q), ∀ j : Fin q, ∃ z : Z3,
      F.move i '' F.rep (shape P.cells) j = F.tile (shape P.cells) (σ j,z) := by
    obtain ⟨σ,hσ⟩ := action i
    exact Exists.intro σ (fun j => (hσ j).imp (fun _ hz => hz.2))
  exact ⟨v,F,hm,coords,action_of_images F P lin G.2 images,G.1,G.2,bnorm,inorm,mnorm⟩

/-- Covering, packing, and whole-tile action follow from the implemented
spatial clauses once the coefficient matrices are decoded. -/
theorem branchSoundness_of_matrices (decode : MatrixDecoding) : BranchSoundness := by
  intro P s hs hc q hq sat
  obtain ⟨_,F,_,_,actions,cov,pack,bn,en,tn⟩ := decodeBranchWitness decode P s hs hc q hq sat
  have b := F.bounds_of_frobenius P bn en tn
  exact ⟨F,b,actions,(F.localChecks_iff_cover_pack b).2 ⟨cov,pack⟩⟩

private theorem local_reindex {q : ℕ} (F : Frame q) (e : Equiv.Perm (Fin q))
    (P : Set V) (n : ℕ) (h : F.LocalChecks P n) : (F.reindex e).LocalChecks P n := by
  constructor
  · intro y hy
    obtain ⟨i,z,hz,ht⟩ := h.cover y hy
    exact ⟨e.symm i,z,hz, by simpa only [Frame.tile, Frame.shift, Frame.rep, Frame.reindex, e.apply_symm_apply] using ht⟩
  · intro i j z hz hn
    have hne : e i ≠ e j ∨ z ≠ 0 := hn.imp_left (fun h eq => h (e.injective eq))
    exact h.pack (e i) (e j) z hz hne

/-- Once its coefficient matrices are encoded, the local tiling and action of
a crystal supply every remaining clause of the actual constructed branch. -/
theorem branchCompleteness_of_matrices (encode : MatrixEncoding) : BranchCompleteness := by
  intro P s hs hc C checks
  obtain ⟨e,w,hw,hm,coords⟩ := encode P s hs hc C
  let F := C.f.reindex e
  have hcard : s.length = P.cells.card := (card_eq_length s hs).symm.trans (congrArg Finset.card hc)
  have b := F.bounds_of_frobenius P C.basis_frobenius C.inverse_frobenius
    (fun i => C.translations_bounded (e i))
  have loc := local_reindex C.f e _ _ checks
  have g := (F.localChecks_iff_cover_pack b).1 loc
  have bs : F.Bounds (shape s.toFinset) s.length := by rwa [hc,hcard]
  have spatial := (spatialTests_iff_global F w coords s hs bs).2 (by simpa only [hc] using g)
  apply (branch_parts s C.q _).2
  refine ⟨w,hw,hm,spatial.1,spatial.2,(actionTest_iff_images F w coords s hs _).2 ?_⟩
  intro i
  let σ := e.trans ((C.table.perm (e i)).trans e.symm)
  refine ⟨σ, ?_⟩
  intro j
  let z := C.table.correction (e i) (e j)
  refine ⟨z,(small_iff_listed _ _).1 (by simpa only [hcard] using C.correction_small (e i) (e j)),?_⟩
  rw [hc]
  simpa [F, Frame.reindex, Frame.rep, Frame.tile, Frame.shift, σ, z] using C.table.rep_image (e i) (e j)

/-- Conditional reduction of tiling existence using an arbitrary-tiling
crystallographic theorem and the two purely matrix-based obligations. -/
theorem sentence_correct_of_matrices (extract : FrameExtraction) (decode : MatrixDecoding)
    (encode : MatrixEncoding) (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) :=
  sentence_correct_of_bridges extract (branchSoundness_of_matrices decode) (branchCompleteness_of_matrices encode) P s hs hc

/-- Recognition in the binary tape model under frame extraction, coefficient
matrix interpretation, real decision and polynomial-time compilation. -/
theorem polynomialRecognition_of_matrices (extract : FrameExtraction) (decode : MatrixDecoding)
    (encode : MatrixEncoding) (decision : BoundedRealDecision) (compiler : CompilerBound) :
    PolynomialIsohedralRecognition :=
  polynomialIsohedralRecognition_of_bridges extract (branchSoundness_of_matrices decode)
    (branchCompleteness_of_matrices encode) decision compiler

end IsohedralPolycube
