module

public import IsohedralPolycube.PointElimination
public import IsohedralPolycube.FormulaSize
public import IsohedralPolycube.FormulaCode

@[expose] public section

namespace IsohedralPolycube.Search.Projection

private def Matrix.atoms : Matrix → ℕ
  | .bot => 0
  | .le _ => 1
  | .neg a => a.atoms
  | .conj a b | .disj a b => a.atoms + b.atoms

private theorem emit_atoms (f : Matrix) : f.emit.atoms = f.atoms := by
  induction f <;> simp_all [Matrix.emit, Formula.atoms, Matrix.atoms]

private theorem root_count (f : Matrix) (i : ℕ) : (f.roots i).length = f.atoms := by
  induction f <;> simp_all [Matrix.roots,Matrix.atoms]

private theorem sample_count (rs : List Fraction) :
    (samples rs).length = 1 + 3*rs.length + rs.length^2 := by
  have rows (xs : List Fraction) :
      (xs.flatMap (fun a => rs.map (mid a))).length = xs.length*rs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [samples,List.length_append,List.length_cons,List.length_nil,List.length_map,rows]
  ring

private theorem substitute_atoms (f : Matrix) (i : ℕ) (s : Fraction) :
    (f.substitute i s).atoms = f.atoms := by
  induction f <;> simp_all [Matrix.atoms,Matrix.substitute]

private theorem elim_atoms (f : Matrix) (i : ℕ) :
    (f.elim i).atoms = (1+3*f.atoms+f.atoms^2)*(1+f.atoms) := by
  have aux (xs : List Fraction) : (xs.foldr (fun s g => Matrix.disj (f.guarded i s) g) .bot).atoms =
      xs.length*(1+f.atoms) := by
    induction xs with
    | nil => simp [Matrix.atoms]
    | cons a xs ih =>
      rw [List.foldr_cons, Matrix.atoms, ih]
      simp only [Matrix.guarded, Matrix.atoms, substitute_atoms, List.length_cons, Nat.succ_mul]
      omega
  rw [Matrix.elim,aux,sample_count,root_count]

private def weight : Formula → ℕ
  | .bot | .eq _ _ | .le _ _ => 1
  | .neg f | .ex _ f => weight f
  | .conj f g | .disj f g => weight f + weight g

private theorem weight_pos (f : Formula) : 0 < weight f := by
  induction f <;> simp_all [weight] <;> omega

private theorem weight_le_bits (f : Formula) : weight f ≤ (formulaCode f).length := by
  induction f <;> simp_all [weight,formulaCode,List.length_append,natCode] <;> omega

private theorem add_powers (a b n : ℕ) : a^(n+1)+b^(n+1) ≤ (a+b)^(n+1) := by
  have ha : a^n ≤ (a+b)^n := Nat.pow_le_pow_left (by omega) _
  have hb : b^n ≤ (a+b)^n := Nat.pow_le_pow_left (by omega) _
  simpa only [pow_succ,Nat.mul_add] using Nat.add_le_add
    (Nat.mul_le_mul_right a ha) (Nat.mul_le_mul_right b hb)

private def exponent (h : ℕ) := 8*4^h

private theorem combine {h : ℕ} (a b : Formula) {u v : ℕ} (ua : u ≤ (2*weight a)^exponent h)
    (vb : v ≤ (2*weight b)^exponent h) : u+v ≤ (2*(weight a+weight b))^exponent h := by
  have hp : 0 < exponent h := by unfold exponent; positivity
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hab := Nat.add_le_add ua vb
  rw [hn] at hab ⊢
  simpa only [Nat.mul_add] using hab.trans (add_powers (2 * weight a) (2 * weight b) n)

private theorem projection_bound (f : Formula) (d h : ℕ) (hf : f.depth ≤ h) :
    (readFormula d f).atoms ≤ (2*weight f)^(exponent h) := by
  induction f generalizing h with
  | bot => exact Nat.zero_le _
  | eq a b =>
    change 2 ≤ 2 ^ exponent h
    have hp : 1 ≤ exponent h := Nat.succ_le_of_lt (by unfold exponent; positivity)
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hp
  | le a b => exact Nat.succ_le_of_lt (by change 0 < 2^exponent h; positivity)
  | neg f ih => exact ih h hf
  | conj a b ha hb =>
    change max a.depth b.depth ≤ h at hf
    exact combine a b (ha h (le_trans (le_max_left _ _) hf)) (hb h (le_trans (le_max_right _ _) hf))
  | disj a b ha hb =>
    change max a.depth b.depth ≤ h at hf
    exact combine a b (ha h (le_trans (le_max_left _ _) hf)) (hb h (le_trans (le_max_right _ _) hf))
  | ex j f ih =>
    change f.depth+1 ≤ h at hf
    cases h with
    | zero => omega
    | succ h =>
      let B := (2*weight f)^exponent h
      have af : (readFormula d f).atoms ≤ B := ih h (by omega)
      have E : 8 ≤ exponent h := by
        unfold exponent
        have : 1 ≤ 4^h := Nat.succ_le_of_lt (by positivity)
        omega
      have w := weight_pos f
      have big : 8 ≤ B := by
        have b1 : 2^3 ≤ (2*weight f)^3 := Nat.pow_le_pow_left (by omega) _
        have b2 : (2*weight f)^3 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
        exact b1.trans b2
      change ((readFormula d f).elim (j-d)).atoms ≤ _
      rw [elim_atoms]
      have major : (1+3*(readFormula d f).atoms+(readFormula d f).atoms^2)*
            (1+(readFormula d f).atoms) ≤ (1+3*B+B^2)*(1+B) := by gcongr
      have budget : (1+3*B+B^2)*(1+B) ≤ B^4 := by
        have h1 : 1 + 3*B+B^2 ≤ 2*B^2 := by nlinarith [Nat.mul_le_mul_left B big]
        have h2 : 1+B ≤ 2*B := by omega
        have h3 := Nat.mul_le_mul h1 h2
        have h4 : 4*B^3 ≤ B^4 := by
          calc 4*B^3 ≤ B*B^3 := Nat.mul_le_mul_right _ (by omega)
               _ = B^4 := by ring
        nlinarith only [h3,h4]
      have e : exponent (h+1) = exponent h * 4 := by simp [exponent,pow_succ]; ring
      simpa only [weight,e,pow_mul,B] using major.trans budget

theorem branch_bits (s : List Z3) (j : ℕ) (hj : j ∈ List.range 48) :
    (formulaCode (allF (tests s (j+1)) id)).length ≤ (formulaCode (sentence s)).length := by
  have withBinders (xs : List ℕ) (f : Formula) : (formulaCode f).length ≤
      (formulaCode (xs.foldr Formula.ex f)).length := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih => simp only [List.foldr_cons, formulaCode,List.length_append]; omega
  have lift (xs : List ℕ) (hx : j ∈ xs) : (formulaCode (branch s (j+1))).length ≤
      (formulaCode (anyF xs (fun i => branch s (i+1)))).length := by
    induction xs with
    | nil => simp at hx
    | cons i xs ih =>
      change _ ≤ (formulaCode (.disj (branch s (i+1)) (anyF xs (fun k => branch s (k+1))))).length
      simp only [formulaCode,List.length_append]
      rcases List.mem_cons.mp hx with rfl|h
      · omega
      · have := ih h; omega
  exact (withBinders (List.range (pointStart (j+1))) (allF (tests s (j+1)) id)).trans (lift _ hj)

/-- Each projected quantifier-free matrix has polynomially many comparisons in
the length of the original word. Each of the three eliminations enumerates
quadratically many samples and copies one Boolean formula per sample. -/
theorem frameMatrix_atom_bound (s : List Z3) (j : ℕ) (hj : j ∈ List.range 48) :
    (frameMatrix s (j+1)).atoms ≤ (2*(formulaCode (sentence s)).length)^512 := by
  let q := j+1
  let f := allF (tests s q) id
  have hd := branch_depth_le s q (List.mem_range.mp hj)
  change ((List.range (pointStart q)).foldr Formula.ex f).depth ≤ _ at hd
  rw [(bound_measures _ _).2.2,List.length_range] at hd
  have bound := projection_bound f (pointStart q) 3 (by omega)
  change (readFormula (pointStart q) f).emit.atoms ≤ _
  rw [emit_atoms]
  change (readFormula (pointStart q) f).atoms ≤ (2*(formulaCode (sentence s)).length)^512
  exact bound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((weight_le_bits f).trans (branch_bits s j hj))) _)

end IsohedralPolycube.Search.Projection
