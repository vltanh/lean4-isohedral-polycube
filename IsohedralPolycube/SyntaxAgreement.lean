module
public import IsohedralPolycube.FormulaCode
@[expose] public section
namespace IsohedralPolycube.SyntaxAgreement
open Search

structure T (a b : Term) : Prop where
  value : ∀ v, a.val v=b.val v
  vars : a.maxVar=b.maxVar
  degree : a.degree=b.degree

structure F (a b : Formula) : Prop where
  truth : ∀ v, a.TrueAt v ↔ b.TrueAt v
  vars : a.maxVar=b.maxVar
  degree : a.degree=b.degree
  depth : a.depth=b.depth

theorem T.refl (a : Term) : T a a := ⟨fun _ => rfl,rfl,rfl⟩
theorem F.refl (a : Formula) : F a a := ⟨fun _ => Iff.rfl,rfl,rfl,rfl⟩
theorem T.add {a b c d} (h : T a c) (k : T b d) : T (.add a b) (.add c d) :=
  ⟨fun v => congrArg₂ (·+·) (h.value v) (k.value v),congrArg₂ max h.vars k.vars,
    congrArg₂ max h.degree k.degree⟩
theorem T.mul {a b c d} (h : T a c) (k : T b d) : T (.mul a b) (.mul c d) :=
  ⟨fun v => congrArg₂ (·*·) (h.value v) (k.value v),congrArg₂ max h.vars k.vars,
    congrArg₂ (·+·) h.degree k.degree⟩
theorem T.sub {a b c d} (h : T a c) (k : T b d) : T (sub a b) (sub c d) :=
  h.add ((T.refl (.const (-1))).mul k)
theorem T.eq {a b c d} (h : T a c) (k : T b d) : F (.eq a b) (.eq c d) :=
  ⟨fun v => by simp only [Formula.TrueAt,h.value,k.value],congrArg₂ max h.vars k.vars,
    congrArg₂ max h.degree k.degree,rfl⟩
theorem T.le {a b c d} (h : T a c) (k : T b d) : F (.le a b) (.le c d) :=
  ⟨fun v => by simp only [Formula.TrueAt,h.value,k.value],congrArg₂ max h.vars k.vars,
    congrArg₂ max h.degree k.degree,rfl⟩

theorem F.neg {a b} (h : F a b) : F (.neg a) (.neg b) :=
  ⟨fun v => not_congr (h.truth v),h.vars,h.degree,h.depth⟩
theorem F.and {a b c d} (h : F a c) (k : F b d) : F (.conj a b) (.conj c d) :=
  ⟨fun v => and_congr (h.truth v) (k.truth v),congrArg₂ max h.vars k.vars,
    congrArg₂ max h.degree k.degree,congrArg₂ max h.depth k.depth⟩
theorem F.or {a b c d} (h : F a c) (k : F b d) : F (.disj a b) (.disj c d) :=
  ⟨fun v => or_congr (h.truth v) (k.truth v),congrArg₂ max h.vars k.vars,
    congrArg₂ max h.degree k.degree,congrArg₂ max h.depth k.depth⟩
theorem F.ex {a b} (h : F a b) (i : ℕ) : F (.ex i a) (.ex i b) :=
  ⟨fun v => exists_congr fun t => h.truth (Function.update v i t),congrArg (max i) h.vars,
    h.degree,congrArg (·+1) h.depth⟩
theorem F.imp {a b c d} (h : F a c) (k : F b d) : F (implies a b) (implies c d) := h.neg.or k
theorem F.iff {a b c d} (h : F a c) (k : F b d) : F (iffF a b) (iffF c d) :=
  (h.imp k).and (k.imp h)

theorem F.all {A} (xs : List A) {p q : A → Formula} (h : ∀ a ∈ xs, F (p a) (q a)) :
    F (allF xs p) (allF xs q) := by
  induction xs with
  | nil => exact .refl _
  | cons a r ih => exact (h a (by simp)).and (ih (fun b hb => h b (by simp [hb])))

theorem F.any {A} (xs : List A) {p q : A → Formula} (h : ∀ a ∈ xs, F (p a) (q a)) :
    F (anyF xs p) (anyF xs q) := by
  induction xs with
  | nil => exact .refl _
  | cons a r ih => exact (h a (by simp)).or (ih (fun b hb => h b (by simp [hb])))

theorem all_map {A B} (xs : List A) (f : A → B) (p : B → Formula) :
    allF (xs.map f) p=allF xs (fun x=>p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a r ih => exact congrArg (Formula.conj (p (f a))) ih

theorem any_map {A B} (xs : List A) (f : A → B) (p : B → Formula) :
    anyF (xs.map f) p=anyF xs (fun x=>p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a r ih => exact congrArg (Formula.disj (p (f a))) ih

theorem F.all_list {A B} {xs : List A} {ys : List B} {k : A → B} (eq : xs.map k=ys)
    {p : A → Formula} {q : B → Formula} (h : ∀ a ∈ xs, F (p a) (q (k a))) :
    F (allF xs p) (allF ys q) := by rw [← eq,all_map]; exact F.all xs h

theorem F.any_list {A B} {xs : List A} {ys : List B} {k : A → B} (eq : xs.map k=ys)
    {p : A → Formula} {q : B → Formula} (h : ∀ a ∈ xs, F (p a) (q (k a))) :
    F (anyF xs p) (anyF ys q) := by rw [← eq,any_map]; exact F.any xs h

theorem F.bind {a b} (h : F a b) (xs : List ℕ) : F (xs.foldr Formula.ex a) (xs.foldr Formula.ex b) := by
  induction xs with
  | nil => exact h
  | cons i r ih => exact ih.ex i

theorem F.point {a b} (h : F a b) (n : ℕ) : F (allPoint n a) (allPoint n b) :=
  (h.neg.bind _).neg

structure Scaled (c : ℝ) (a b : Term) : Prop where
  value : ∀ v, a.val v=c*b.val v
  vars : a.maxVar=b.maxVar
  degree : a.degree=b.degree

theorem Scaled.le {r a b c d} (hr : 0<r) (h : Scaled r a c) (k : Scaled r b d) :
    F (.le a b) (.le c d) :=
  ⟨fun v => by simp only [Formula.TrueAt,h.value,k.value,mul_le_mul_iff_right₀ hr],
    congrArg₂ max h.vars k.vars,congrArg₂ max h.degree k.degree,rfl⟩

end IsohedralPolycube.SyntaxAgreement
