module

public import IsohedralPolycube.Sentence

@[expose] public section

namespace IsohedralPolycube.Search

/-- Number of atomic equalities and inequalities in the expanded formula tree.
Repeated occurrences are counted separately and Boolean constants contribute zero. -/
def Formula.atoms : Formula → ℕ
  | .bot => 0
  | .eq _ _ | .le _ _ => 1
  | .neg f | .ex _ f => f.atoms
  | .conj f g | .disj f g => f.atoms + g.atoms

private theorem fold_sum {α} (xs : List α) (p : α → Formula) :
    (allF xs p).atoms = (xs.map fun x => (p x).atoms).sum ∧
    (anyF xs p).atoms = (xs.map fun x => (p x).atoms).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    change (p a).atoms+(allF l p).atoms = _ ∧ (p a).atoms+(anyF l p).atoms = _
    constructor
    · rw [ih.1] <;> rfl
    · rw [ih.2] <;> rfl

private theorem uniform_sum {α} (xs : List α) (p : α → ℕ) (a : ℕ)
    (h : ∀ x ∈ xs, p x = a) : (xs.map p).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.succ_mul,Nat.add_comm]

private theorem ceiling_sum {α} (xs : List α) (p : α → ℕ) (a : ℕ)
    (h : ∀ x ∈ xs, p x ≤ a) : (xs.map p).sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have h' := Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
    simpa [Nat.succ_mul,Nat.add_comm] using h'

private theorem and_exact {α} (xs : List α) (p : α → Formula) (a : ℕ)
    (h : ∀ x ∈ xs, (p x).atoms = a) : (allF xs p).atoms = xs.length * a :=
  (fold_sum xs p).1.trans (uniform_sum xs _ a h)

private theorem or_exact {α} (xs : List α) (p : α → Formula) (a : ℕ)
    (h : ∀ x ∈ xs, (p x).atoms = a) : (anyF xs p).atoms = xs.length * a :=
  (fold_sum xs p).2.trans (uniform_sum xs _ a h)

private theorem and_bound {α} (xs : List α) (p : α → Formula) (a : ℕ)
    (h : ∀ x ∈ xs, (p x).atoms ≤ a) : (allF xs p).atoms ≤ xs.length * a :=
  (fold_sum xs p).1.le.trans (ceiling_sum xs _ a h)

private theorem or_bound {α} (xs : List α) (p : α → Formula) (a : ℕ)
    (h : ∀ x ∈ xs, (p x).atoms ≤ a) : (anyF xs p).atoms ≤ xs.length * a :=
  (fold_sum xs p).2.le.trans (ceiling_sum xs _ a h)

private theorem member_count (s : List Z3) (o : Bool) (x : Vec) :
    (member s o x).atoms = s.length * 6 := by
  apply or_exact
  intro z _
  cases o <;> rfl

private theorem tile_count (s : List Z3) (i : ℕ) (z : Z3) (o : Bool) (x : Vec) :
    (tileAt s i z o x).atoms = s.length * 6 := member_count _ _ _

private theorem binds_count (xs : List ℕ) (f : Formula) :
    (xs.foldr Formula.ex f).atoms = f.atoms := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem allPoint_count (d : ℕ) (f : Formula) : (allPoint d f).atoms = f.atoms := by
  unfold allPoint
  change (((List.range 3).map (d+·)).foldr Formula.ex (.neg f)).atoms = _
  exact binds_count _ _

private theorem cover_count (s : List Z3) (q : ℕ) (sh : List Z3) :
    (coverTest s q sh).atoms = 6 + q*(sh.length*(s.length*6)) := by
  unfold coverTest
  rw [allPoint_count]
  change 6+(anyF (List.range q) _).atoms = _
  congr 1
  rw [or_exact _ _ (sh.length*(s.length*6)) (fun i _ =>
    or_exact _ _ _ (fun z _ => tile_count s i z false _)), List.length_range]

private theorem pack_ceiling (s : List Z3) (q : ℕ) (sh : List Z3) :
    (packTest s q sh).atoms ≤ q*(q*(sh.length*(12*s.length))) := by
  unfold packTest
  refine (and_bound _ _ (q*(sh.length*(12*s.length))) ?_).trans (by simp)
  intro i _
  refine (and_bound _ _ (sh.length*(12*s.length)) ?_).trans (by simp)
  intro j _
  apply and_bound
  intro z _
  split
  · exact Nat.zero_le _
  · rw [allPoint_count]
    change (tileAt s i 0 true _).atoms+(tileAt s j z true _).atoms ≤ _
    simp only [tile_count]
    omega

private theorem lattice_count (q : ℕ) (sh : List Z3) :
    (latticeTest q sh).atoms = q*(3*(sh.length*3)) := by
  unfold latticeTest
  rw [and_exact _ _ (3*(sh.length*3)) (by
    intro i _
    apply and_exact
    intro j _
    apply or_exact
    intro z _
    rfl), List.length_range]

private theorem action_ceiling (s : List Z3) (q : ℕ) (sh : List Z3) :
    (actionTest s q sh).atoms ≤ q*(q.factorial*(q*(sh.length*(24*s.length)))) := by
  unfold actionTest
  have card : (List.range q).permutations.length = q.factorial := by
    rw [List.length_permutations,List.length_range]
  refine (and_bound _ _ (q.factorial*(q*(sh.length*(24*s.length)))) ?_).trans (by simp)
  intro i _
  refine (or_bound _ _ (q*(sh.length*(24*s.length))) ?_).trans (by rw [card])
  intro π _
  refine (and_bound _ _ (sh.length*(24*s.length)) ?_).trans (by simp)
  intro j _
  dsimp only
  split
  · apply or_bound
    intro z _
    rw [allPoint_count]
    change ((member s false _).atoms+(tileAt s _ z false _).atoms) +
      ((tileAt s _ z false _).atoms+(member s false _).atoms) ≤ _
    simp only [member_count,tile_count]
    omega
  · exact Nat.zero_le _

/-- Uniform upper bound on the number of atomic constraints in each branch.
The parameters count input voxels, shifts, and orbit representatives. -/
def atomBudget (n shifts q : ℕ) : ℕ :=
  31 + 10*q + q*(shifts*(n*6)) + q*(q*(shifts*(12*n))) +
    q*(3*(shifts*3)) + q*(q.factorial*(q*(shifts*(24*n))))

private theorem branch_counts (s : List Z3) (q : ℕ) :
    q*((shifts (200000*s.length)).length*(s.length*6)) ≤ (branch s q).atoms ∧
    (branch s q).atoms ≤ atomBudget s.length (shifts (200000*s.length)).length q := by
  let sh := shifts (200000*s.length)
  have packs := pack_ceiling s q sh
  have acts := action_ceiling s q sh
  have rigid : (allF (List.range q) (rigidTest s.length)).atoms = q*10 := by
    rw [and_exact _ _ 10 (fun _ _ => rfl), List.length_range]
  have count : (branch s q).atoms = 9+(2+(2+(12+((allF (List.range q) (rigidTest s.length)).atoms +
      ((coverTest s q sh).atoms+((packTest s q sh).atoms+
      ((latticeTest q sh).atoms+((actionTest s q sh).atoms+0)))))))) := by
    unfold branch
    rw [binds_count] <;> rfl
  change q*(sh.length*(s.length*6)) ≤ _ ∧ _ ≤ atomBudget s.length sh.length q
  rw [count,rigid,cover_count,lattice_count]
  unfold atomBudget
  constructor <;> omega

private theorem atomBudget_mono (n m : ℕ) {q Q : ℕ} (h : q ≤ Q) :
    atomBudget n m q ≤ atomBudget n m Q := by
  unfold atomBudget
  gcongr <;> first | exact h | exact Nat.factorial_le h

/-- The actual disjunction has quartic growth in the voxel count. Its one-
representative cover test gives the lower bound. All at most 48 branches,
including their permutation and whole-tile tests, contribute to the upper bound. -/
theorem sentence_atom_bounds (s : List Z3) :
    6*s.length*(400000*s.length+1)^3 ≤ (sentence s).atoms ∧
    (sentence s).atoms ≤ 48*atomBudget s.length ((400000*s.length+1)^3) 48 := by
  have L : (shifts (200000*s.length)).length = (400000*s.length+1)^3 := by
    rw [shifts_length]
    congr 2 <;> ring
  constructor
  · have lower := (branch_counts s 1).1
    rw [L] at lower
    have first : (branch s 1).atoms ≤ (sentence s).atoms := by
      change (branch s 1).atoms ≤ (branch s 1).atoms +
        (anyF (List.range' 1 47) (fun j => branch s (j+1))).atoms
      omega
    have perm : 6*s.length*(400000*s.length+1)^3 = 1*((400000*s.length+1)^3*(s.length*6)) := by ring
    rw [perm]
    exact lower.trans first
  · unfold sentence
    refine (or_bound _ _ (atomBudget s.length ((400000*s.length+1)^3) 48) ?_).trans (by simp)
    intro j hj
    have h := (branch_counts s (j+1)).2
    rw [L] at h
    exact h.trans (atomBudget_mono _ _ (List.mem_range.mp hj))

end IsohedralPolycube.Search
