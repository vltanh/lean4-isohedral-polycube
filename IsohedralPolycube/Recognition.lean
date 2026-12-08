module

public import IsohedralPolycube.FrameBounds
public import IsohedralPolycube.Bounds
public import IsohedralPolycube.VoxelPacking

@[expose] public section

namespace IsohedralPolycube
open Search

/-- A bounded presentation of an already existing infinite tiling. No finite
search, first-order formula or decision procedure is assumed in this record. -/
structure Crystal (P : Polycube) where
  q : ℕ
  small : q ≤ 48
  f : Frame q
  table : f.ActionTable (shape P.cells)
  covers : ∀ x, ∃ j, x ∈ f.tile (shape P.cells) j
  packs : ∀ u v, u ≠ v → Disjoint (interior (f.tile (shape P.cells) u))
    (interior (f.tile (shape P.cells) v))
  det_eq : |LinearMap.det f.basis.toLinearMap| = (q*P.cells.card : ℕ)
  basis_frobenius : (∑ j : Axis, ‖f.basis (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ (1000*(P.cells.card : ℝ))^2
  inverse_frobenius : (∑ j : Axis, ‖f.basis.symm (EuclideanSpace.single j (1 : ℝ))‖^2) ≤ 10^2
  translations_bounded : ∀ i, ‖f.move i 0‖ ≤ 2000*(P.cells.card : ℝ)

/-- The coordinate box bounds follow from connectivity, the Frobenius bounds,
and the translations. They require no separate witness in the crystal. -/
theorem Crystal.bounds {P : Polycube} (C : Crystal P) : C.f.Bounds (shape P.cells) P.cells.card :=
  C.f.bounds_of_frobenius P C.basis_frobenius C.inverse_frobenius C.translations_bounded

/-- The correction vector of every representative product lies in the search
box. Evaluating the tile equality at one point bounds its physical shift by
6004n in each coordinate, and the inverse-basis estimate gives 180120n. -/
theorem Crystal.correction_small {P : Polycube} (C : Crystal P) (i j : Fin C.q) :
    Frame.Small P.cells.card (C.table.correction i j) := by
  obtain ⟨a,ha⟩ := P.nonempty
  let p : V := zvec a - centre P.cells
  have hp : p ∈ shape P.cells := by
    refine ⟨a, ha, ?_⟩
    change (zvec a - centre P.cells) + centre P.cells ∈ cube a
    rw [sub_add_cancel]
    intro k
    change |(a k : ℝ) - (a k : ℝ)| ≤ 1/2
    norm_num
  have moveNorm (t : Fin C.q) (x : V) :
      ‖C.f.move t x‖ ≤ ‖x‖ + 2000*(P.cells.card : ℝ) := by
    have eqn : ‖C.f.move t x - C.f.move t 0‖ = ‖x‖ := by
      simpa only [dist_eq_norm, sub_zero] using (C.f.move t).dist_eq x 0
    calc
      _ = ‖(C.f.move t x - C.f.move t 0) + C.f.move t 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖C.f.move t x - C.f.move t 0‖ + ‖C.f.move t 0‖ := norm_add_le _ _
      _ ≤ _ := by rw [eqn]; exact add_le_add le_rfl (C.translations_bounded t)
  let x := C.f.move i (C.f.move j p)
  have hx : ‖x‖ ≤ 4002*(P.cells.card : ℝ) := by
    change ‖C.f.move i (C.f.move j p)‖ ≤ _
    linarith [moveNorm i (C.f.move j p), moveNorm j p, P.shape_norm_le hp]
  let z := C.table.correction i j
  have mem : x ∈ translate (C.f.shift z) (C.f.rep (shape P.cells) (C.table.perm i j)) := by
    rw [← C.table.rep_image i j]
    exact ⟨C.f.move j p, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨y,hy,he⟩ := mem
  change y + C.f.shift z = x at he
  have delta : C.f.shift z = x-y := by rw [← he]; abel
  have coordBound (k : Axis) : |C.f.shift z k| ≤ 6004*(P.cells.card : ℝ) := by
    rw [delta]
    change |x k-y k| ≤ _
    have ex : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
    have tri := abs_sub_le (x k) 0 (y k)
    simp only [sub_zero, zero_sub, abs_neg] at tri
    linarith [C.bounds.rep_bound _ y hy k]
  intro k
  have H := C.bounds.inverse_bound z _ coordBound k
  change |(z k : ℝ)| ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) P.cells.card]

/-- The elementary three-dimensional part of the geometry-of-numbers bound.
In a successively projected, size-reduced shortest basis, a projected lift has
length² at most rNext² + rPrev²/4; positivity allows the weaker 3/4 factor. -/
theorem gramBounds (r1 r2 r3 n : ℝ) (h1 : 1 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3)
    (h12 : 3*r1^2 ≤ 4*r2^2) (h23 : 3*r2^2 ≤ 4*r3^2)
    (hvol : r1*r2*r3 ≤ 48*n) :
    3/4 ≤ r1 ∧ 3/4 ≤ r2 ∧ 3/4 ≤ r3 ∧ r1 ≤ 86*n ∧ r2 ≤ 86*n ∧ r3 ≤ 86*n := by
  have p : 1 ≤ r1^2 := by nlinarith [sq_nonneg (r1-1)]
  have p2 : 3/4 ≤ r2^2 := by linarith
  have p3 : 9/16 ≤ r3^2 := by linarith
  have b1 : 3/4 ≤ r1 := by linarith
  have b2 : 3/4 ≤ r2 := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (by linarith : 0 < 3/4+r2)]
  have b3 : 3/4 ≤ r3 := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (by linarith : 0 < 3/4+r3)]
  have hprod (u v : ℝ) (hu : 3/4 ≤ u) (hv : 3/4 ≤ v) : 9/16 ≤ u*v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have h0 : 0 ≤ n := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ r1) h2) h3]
  refine ⟨b1,b2,b3,?_,?_,?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ r1) (sub_nonneg.mpr (hprod _ _ b2 b3))]
  · nlinarith [mul_nonneg h2 (sub_nonneg.mpr (hprod _ _ b1 b3))]
  · nlinarith [mul_nonneg h3 (sub_nonneg.mpr (hprod _ _ b1 b2))]

/-- Geometric completeness, proof in manuscript §§1–2. The ambient group is
the full group of Euclidean tiling symmetries; it is discrete by finite tile
stabilizers and bounded local packing, and cocompact by transitivity. First
Bieberbach gives its translation lattice. Its point group has order at most
48, so the translation orbit representatives number at most 48. Volumes give
covolume q*n and the open unit insphere gives first minimum at least 1.
Successive projection and size-reduction give the displayed matrix bounds.
Choose actual symmetries sending the base tile to reduced representatives;
composition and conjugation give the action table, including stabilizers. -/
def FrameExtraction : Prop :=
  ∀ P : Polycube, HasIsohedralTiling (shape P.cells) → Nonempty (Crystal P)

theorem Crystal.localChecks {P} (C : Crystal P) : C.f.LocalChecks (shape P.cells) P.cells.card :=
  (C.f.localChecks_iff_cover_pack C.bounds).2 ⟨C.covers, C.packs⟩

/-- Interpret the explicit bounded integer disjunction in `Search.shifts`. -/
theorem mem_shifts (m : ℕ) (z : Z3) : z ∈ Search.shifts m ↔
    ∀ i : Axis, |z i| ≤ (m : ℤ) := by
  -- The list is the cartesian cube of the consecutive integers -m,...,m.
  classical
  have line (a : ℤ) : a ∈ (List.range (2*m+1)).map (fun j => (j:ℤ)-(m:ℤ)) ↔ |a| ≤ (m:ℤ) := by
    simp only [List.mem_map, List.mem_range, abs_le]
    constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · rintro ⟨hl,hr⟩
      refine ⟨(a+(m:ℤ)).toNat, ?_, ?_⟩ <;> omega
  constructor
  · intro h
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have ha' := (line a).mp ha
    have hb' := (line b).mp hb
    have hc' := (line c).mp hc
    intro i; fin_cases i <;> assumption
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨z 0,(line _).mpr (h 0),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨z 1,(line _).mpr (h 1),?_⟩
    apply List.mem_map.mpr
    exact ⟨z 2,(line _).mpr (h 2),by ext k; fin_cases k <;> rfl⟩

/-- Packing and coverage for the explicitly enumerated integer offsets.
The tested Euclidean points still range over their respective sets. -/
def Frame.IndexedChecks {q : ℕ} (F : Frame q) (P : Set V) (n : ℕ) : Prop :=
  (∀ y ∈ F.cell, ∃ i, ∃ z ∈ Search.shifts (200000 * n), y ∈ F.tile P (i, z)) ∧
  (∀ i j, ∀ z ∈ Search.shifts (200000 * n), (i ≠ j ∨ z ≠ 0) →
    Disjoint (interior (F.rep P i)) (interior (F.tile P (j, z))))

theorem small_iff_listed (n : ℕ) (z : Z3) :
    Frame.Small n z ↔ z ∈ Search.shifts (200000 * n) := by
  rw [mem_shifts]
  change (∀ i, |(z i : ℝ)| ≤ 200000 * (n : ℝ)) ↔ ∀ i, |z i| ≤ ((200000 * n : ℕ) : ℤ)
  constructor <;> intro h i <;> have hi := h i <;> exact_mod_cast hi

theorem Frame.indexedChecks_iff_local {q : ℕ} (F : Frame q) (P : Set V) (n : ℕ) :
    F.IndexedChecks P n ↔ F.LocalChecks P n := by
  constructor
  · rintro ⟨hc, hp⟩
    constructor
    · intro y hy
      obtain ⟨i, z, hz, ht⟩ := hc y hy
      exact ⟨i, z, (small_iff_listed n z).2 hz, ht⟩
    · intro i j z hz
      exact hp i j z ((small_iff_listed n z).1 hz)
  · intro h
    constructor
    · intro y hy
      obtain ⟨i, z, hz, ht⟩ := h.cover y hy
      exact ⟨i, z, (small_iff_listed n z).1 hz, ht⟩
    · intro i j z hz
      exact h.pack i j z ((small_iff_listed n z).2 hz)

/-- Under explicit coordinate bounds, a prescribed lattice orbit tiles space
exactly when coverage and interior-packing tests pass on the stated shift list. -/
theorem Frame.indexedChecks_iff_cover_pack {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) :
    F.IndexedChecks P n ↔
      (∀ x, ∃ t, x ∈ F.tile P t) ∧
      (∀ t u, t ≠ u → Disjoint (interior (F.tile P t)) (interior (F.tile P u))) :=
  (F.indexedChecks_iff_local P n).trans (F.localChecks_iff_cover_pack bounds)

/-- When representative isometries act on the lattice and on the cosets as
specified by the action table, the bounded tests yield a tile-transitive tiling. -/
theorem Frame.indexedChecks_isohedral {q : ℕ} (F : Frame q) (P : Set V)
    (n : ℕ) (bounds : F.Bounds P n) (action : F.ActionTable P)
    (checks : F.IndexedChecks P n) : HasIsohedralTiling P :=
  F.sound bounds action ((F.indexedChecks_iff_local P n).1 checks)

/-- Semantic bridge from the *implemented* formula to a bounded geometric
frame. Interpret B,E as mutually inverse matrices and Q as orthogonal maps.
The three images of basis vectors selected by normL give an integral matrix
with determinant ±1. Compact P cannot equal a nonzero translate of itself;
packing forces the coset permutation to map the base to i with correction 0.
The open-cube test agrees with tile-interior packing because an open intersection
cannot be covered by finitely many face planes. The inverse Frobenius bound
and rep radius yield the coordinate bounds used in Geometry.localize. -/
def BranchSoundness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ q : ℕ, 0 < q → (Search.branch s q).TrueAt (fun _ => 0) →
      ∃ F : Frame q, F.Bounds (shape P.cells) P.cells.card ∧
        Nonempty (F.ActionTable (shape P.cells)) ∧ F.LocalChecks (shape P.cells) P.cells.card

/-- Fill the matrix assignments in the opposite direction, choosing base index
zero by reindexing. Each representative isometry is `x ↦ Q_i*x+t_i`. Its
conjugate on the lattice has columns B⁻¹Q_i B e_j. Every correction vector
is B⁻¹(Q_i t_j+t_i−t_k) because the shapes were centred at their centroid.
Both have norm less than 200000*n. Use mem_shifts for the finite lists. -/
def BranchCompleteness : Prop :=
  ∀ (P : Polycube) (s : List Z3), s.Nodup → s.toFinset = P.cells →
    ∀ C : Crystal P, C.f.LocalChecks (shape P.cells) P.cells.card →
      (Search.branch s C.q).TrueAt (fun _ => 0)

theorem sentence_correct_of_bridges (extract : FrameExtraction) (decode : BranchSoundness)
    (encode : BranchCompleteness) (P : Polycube) (s : List Z3) (hs : s.Nodup)
    (hc : s.toFinset = P.cells) :
    (Search.sentence s).TrueAt (fun _ => 0) ↔ HasIsohedralTiling (shape P.cells) := by
  rw [Search.sentence, Search.anyF_spec]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨F,b,⟨a⟩,c⟩ := decode P s hs hc (j+1) (Nat.zero_lt_succ j) hj
    exact F.sound b a c
  · intro h
    obtain ⟨C⟩ := extract P h
    have hq : 0 < C.q := Nat.zero_lt_of_lt C.f.base.isLt
    refine ⟨C.q-1,List.mem_range.mpr (by have := C.small; omega),?_⟩
    have he : C.q-1+1=C.q := by omega
    rw [he]; exact encode P s hs hc C C.localChecks

/-! Bit complexity uses a single-tape Turing machine over {0,1,blank}. A step
reads one symbol, writes one symbol and moves left or right. Accept and reject
are distinct halting outcomes. The input has a self-delimiting binary integer
encoding. Output below is the decision bit, so charged output length is one. -/
abbrev Word := List Bool
inductive Op (n : ℕ) where
  | halt (answer : Bool)
  | step (next : Fin (n+1)) (symbol : Option Bool) (right : Bool)
structure Machine where
  n : ℕ
  rule : Fin (n+1) → Option Bool → Op n
structure Tape where
  left : List (Option Bool)
  here : Option Bool
  right : List (Option Bool)

def Tape.move (t : Tape) (sym : Option Bool) (right : Bool) : Tape :=
  if right then ⟨sym::t.left,t.right.head?.join,t.right.tail⟩
  else ⟨t.left.tail,t.left.head?.join,sym::t.right⟩

def Machine.run (m : Machine) : ℕ → Fin (m.n+1) → Tape → Option Bool
  | 0, _, _ => none
  | k+1, s, tape => match m.rule s tape.here with
    | .halt b => some b
    | .step t sym right => m.run k t (tape.move sym right)

def answer (m : Machine) (w : Word) (fuel : ℕ) :=
  m.run fuel 0 ⟨[],w.head?, w.tail.map some⟩

def bits (n : ℕ) : Word := if h : n=0 then [] else decide (n%2=1)::bits (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def natCode (n : ℕ) : Word := let b := bits n; List.replicate b.length true ++ [false] ++ b

def intCode (z : ℤ) : Word := [decide (z<0)] ++ natCode z.natAbs

def voxelsCode (s : List Z3) : Word := natCode s.length ++ s.flatMap fun z =>
  intCode (z 0) ++ intCode (z 1) ++ intCode (z 2)

/-- Prefix codes for terms and formulas. Rational constants include a signed
binary numerator and an unsigned, positive, binary denominator. -/
def termCode : Term → Word
  | .var i => [false,false] ++ natCode i
  | .const r => [false,true] ++ intCode r.num ++ natCode r.den
  | .add a b => [true,false] ++ termCode a ++ termCode b
  | .mul a b => [true,true] ++ termCode a ++ termCode b

def formulaCode : Formula → Word
  | .bot => natCode 0
  | .eq a b => natCode 1 ++ termCode a ++ termCode b
  | .le a b => natCode 2 ++ termCode a ++ termCode b
  | .neg a => natCode 3 ++ formulaCode a
  | .conj a b => natCode 4 ++ formulaCode a ++ formulaCode b
  | .disj a b => natCode 5 ++ formulaCode a ++ formulaCode b
  | .ex i a => natCode 6 ++ natCode i ++ formulaCode a

/-- This is a time bound on actual Turing computations over encoded inputs. -/
def BinaryPolytime {A : Type} (encode : A → Word) (yes : A → Prop) : Prop :=
  ∃ (m : Machine) (c k : ℕ), ∀ a, ∃ b, answer m (encode a) (c*((encode a).length+1)^k) = some b ∧
    (b=true ↔ yes a)

abbrev BoundedFormula := {f : Formula // f.maxVar ≤ 600 ∧ f.degree ≤ 10 ∧ f.depth ≤ 600}

/-- Quantitative real quantifier elimination in the explicit binary tape model. -/
def BoundedRealDecision : Prop := BinaryPolytime (fun f : BoundedFormula => formulaCode f.val)
    (fun f => f.val.TrueAt (fun _ => 0))

/-- Polynomial-time precomposition with the explicit function `Search.sentence`.
A finite tape transducer writes the prefix codes by nested loops. Integer-vector
loops have (400000*n+1)^3 entries, q≤48, and 48! is a fixed constant. No loop
nest growing with n is needed except scanning/copying the explicit input or
formula. All offsets, sums of integer coordinates and rational numerators have
bit length polynomial in the input length. A multi-tape construction can be
converted to the one-tape cost model by quadratic simulation overhead. -/
def CompilerBound : Prop :=
  ∀ (bound : ∀ s : List Z3, (Search.sentence s).maxVar ≤ 600 ∧
      (Search.sentence s).degree ≤ 10 ∧ (Search.sentence s).depth ≤ 600)
    (test : BoundedFormula → Prop),
    BinaryPolytime (fun f : BoundedFormula => formulaCode f.val) test →
      BinaryPolytime voxelsCode (fun s => test ⟨Search.sentence s, bound s⟩)

/-- Winslow's recognition question on the promise of a nonempty, duplicate-free,
face-connected list. Membership on invalid encodings is outside the promise. -/
def PolynomialIsohedralRecognition : Prop :=
    ∃ (m : Machine) (C k : ℕ), ∀ (P : Polycube) (s : List Z3),
      s.Nodup → s.toFinset = P.cells → ∃ b,
        answer m (voxelsCode s) (C*((voxelsCode s).length+1)^k) = some b ∧
        (b=true ↔ HasIsohedralTiling (shape P.cells))

/-- Logical composition only. Its five named premises are the remaining
mathematical and machine-implementation obligations of the full recognizer. -/
theorem polynomialIsohedralRecognition_of_bridges
    (extract : FrameExtraction) (decode : BranchSoundness) (encode : BranchCompleteness)
    (decision : BoundedRealDecision) (compiler : CompilerBound) : PolynomialIsohedralRecognition := by
  obtain ⟨m,C,k,h⟩ := compiler sentence_bounds (fun f => f.val.TrueAt (fun _ => 0)) decision
  refine ⟨m,C,k,?_⟩
  intro P s hs hc
  obtain ⟨b,ht,hb⟩ := h s
  exact ⟨b,ht,hb.trans (sentence_correct_of_bridges extract decode encode P s hs hc)⟩

end IsohedralPolycube
