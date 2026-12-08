module

public import IsohedralPolycube.StackClock
public import IsohedralPolycube.MarkedCopies

@[expose] public section
noncomputable section
namespace IsohedralPolycube.StackClock
open SymbolSweep

/-- A finite stack-machine execution before its final output instruction. -/
inductive Moves (p : Table Q R A) : ℕ → Config Q R A → Config Q R A → Prop where
  | refl (x) : Moves p 0 x x
  | step {x y z k} (h : next p x=.inl y) (tail : Moves p k y z) : Moves p (k+1) x z

theorem Moves.one {p : Table Q R A} {x y} (h : next p x=.inl y) : Moves p 1 x y := .step h (.refl _)

theorem Moves.append {p : Table Q R A} {n m x y z} (a : Moves p n x y) (b : Moves p m y z) :
    Moves p (n+m) x z := by
  induction a with
  | refl => simpa using b
  | step h t ih => simpa [Nat.succ_add] using Moves.step h (ih b)

private theorem cap_step (rs : List R) (p : Table Q R A) (K : ℕ)
    (limited : ∀ q h q' e,p q h=.move q' e → ∀r,((e r).put).length≤K) {x y : Config Q R A}
    (h : next p x=.inl y) : (raw rs y).length≤(raw rs x).length+rs.length*K := by
  unfold next at h
  split at h <;> try contradiction
  rename_i q e act
  cases h
  have aux (r : R) : ((e r).apply (x.stack r)).length≤(x.stack r).length+K := by
    have lim := limited _ _ _ _ act r
    unfold Edit.apply
    cases (e r).pop <;> simp <;> omega
  simp only [raw,List.length_cons,Nat.succ_le_succ_iff]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,block,List.length_map,Nat.succ_mul] at *
    omega

/-- Bounded local writes imply linear workspace in the input stack length
and number of transitions. This packages the physical single-tape clock for
any parser with a linear transition bound. -/
theorem compile_linear [Fintype Q] [Fintype R] [Fintype A] (rs : List R) (covers : ∀ r,r∈rs)
    (p : Table Q R A) (K T : ℕ) (start : X→Config Q R A) (out : X→Word)
    (limited : ∀ q h q' e,p q h=.move q' e → ∀r,((e r).put).length≤K)
    (trace : ∀ x,∃ k y,k≤T*((raw rs (start x)).length+1) ∧ Moves p k (start x) y ∧ next p y=.inr (out x)) :
    PolynomialWriter (fun x => code rs (start x)) out := by
  let B := rs.length*K
  let G := Fintype.card (Cell Q R A)
  have path {c y : Config Q R A} {k : ℕ} {w : Word} (m : Moves p k c y) :
      ∀ room, G*((raw rs c).length+k*B)≤room → next p y=.inr w →
      BoundedLoop.Path (code rs) (next p) room c (k+1) w := by
    induction m with
    | refl c =>
      intro room bound done
      refine .done ?_ done
      exact (MarkedCopies.glyph_budget _).2.trans (by simpa using bound)
    | @step u v z k step tail ih =>
      intro room bound done
      refine .more ?_ step (ih room ?_ done)
      · exact (MarkedCopies.glyph_budget _).2.trans
          ((Nat.mul_le_mul_left G (Nat.le_add_right _ _)).trans bound)
      · have le := cap_step rs p K limited step
        apply le_trans _ bound
        apply Nat.mul_le_mul_left
        dsimp [B] at *; rw [Nat.succ_mul]; omega
  apply clocked rs covers p start out (T+1) 1 (G*(1+T*B)) 1
  intro x
  obtain ⟨k,y,lim,m,done⟩ := trace x
  have rawle := (MarkedCopies.glyph_budget (raw rs (start x))).1
  change _≤(code rs (start x)).length at rawle
  let N := (code rs (start x)).length+1
  have rk : (raw rs (start x)).length+1≤N := by dsimp [N]; omega
  have kk := lim.trans (Nat.mul_le_mul_left T rk)
  refine ⟨k+1,by simp only [pow_one]; dsimp [N] at kk; nlinarith,?_⟩
  apply path m _ _ done
  simp only [pow_one]
  calc
    _ ≤ G*(N+(T*N)*B) := Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_right B kk))
    _ = _ := by dsimp [N]; ring

/-- For a fixed finite table, the total number of cells added in a single
instruction has a common finite bound. Thus a trace polynomial in input
length gives a physical polynomial writer without a separate space proof. -/
theorem compile_poly [Fintype Q] [Fintype R] [Fintype A] (rs : List R) (covers : ∀r,r∈rs)
    (p : Table Q R A) (T a : ℕ) (start : X→Config Q R A) (out : X→Word)
    (trace : ∀ x,∃ k y,k≤T*((raw rs (start x)).length+1)^a ∧ Moves p k (start x) y ∧
        next p y=.inr (out x)) :
    PolynomialWriter (fun x => code rs (start x)) out := by
  classical
  let size := fun (v : Q × Heads R A × R) => match p v.1 v.2.1 with
    | .move _ e => ((e v.2.2).put).length
    | _ => 0
  let K := Finset.univ.sup size
  have limited (q h q' e) (a : p q h=.move q' e) (r : R) : ((e r).put).length≤K := by
    simpa [size,a,K] using
      (Finset.le_sup (f:=size) (Finset.mem_univ (q,h,r)))
  let B := rs.length*K
  let G := Fintype.card (Cell Q R A)
  have path {c y : Config Q R A} {k : ℕ} {w : Word} (m : Moves p k c y) :
      ∀ room,G*((raw rs c).length+k*B)≤room → next p y=.inr w →
      BoundedLoop.Path (code rs) (next p) room c (k+1) w := by
    induction m with
    | refl c =>
      intro room lim done
      exact .done ((MarkedCopies.glyph_budget _).2.trans (by simpa using lim)) done
    | @step x y z k step tail ih =>
      intro room lim done
      refine .more ?_ step (ih room ?_ done)
      · exact (MarkedCopies.glyph_budget _).2.trans
          ((Nat.mul_le_mul_left G (Nat.le_add_right _ _)).trans lim)
      · have le := cap_step rs p K limited step
        apply le_trans _ lim
        apply Nat.mul_le_mul_left
        dsimp [B] at *; rw [Nat.succ_mul]; omega
  apply clocked rs covers p start out (T+1) (a+1) (G*(1+T*B)) (a+1)
  intro x
  obtain ⟨k,y,lim,m,done⟩ := trace x
  let N := (code rs (start x)).length+1
  have one : 1≤N := Nat.succ_pos _
  have rawle := (MarkedCopies.glyph_budget (raw rs (start x))).1
  change _≤(code rs (start x)).length at rawle
  have rk : (raw rs (start x)).length+1≤N := Nat.succ_le_succ rawle
  have pp : 1≤N^a := Nat.one_le_pow _ _ one
  have po : N^a≤N^(a+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ one
  have nn : N≤N^(a+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ pp
  have kk : k≤T*N^(a+1) :=
    lim.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left rk _).trans po))
  change ∃ n≤(T+1)*N^(a+1),_
  refine ⟨k+1,by rw [Nat.succ_mul]; have := one.trans nn; omega,?_⟩
  apply path m _ _ done
  change G*((raw rs (start x)).length+k*B)≤G*(1+T*B)*N^(a+1)
  calc
    _ ≤ G*(N^(a+1)+(T*N^(a+1))*B) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add ((Nat.le_succ _).trans (rk.trans nn)) (Nat.mul_le_mul_right B kk))
    _ = _ := by ring

end IsohedralPolycube.StackClock
