module

public import Mathlib

/-!
# Polynomial-time recognition of isohedral polycubes

A polycube is a nonempty finite face-connected union of closed unit cubes with
integer centres. Its realization is translated to put its centroid at the origin.
An isohedral tiling covers Euclidean three-space with pairwise interior-disjoint
copies. A symmetry of the entire tiling takes the distinguished tile to any
other tile. The isometries may include reflections and the copies may meet along
parts of faces.

The input lists the centres without duplicates. The code gives the list length
and then each signed integer coordinate in order. The magnitude code records the
length of the binary digits, a separator, and the digits in increasing order of
significance. The first theorem states that the code determines the list.

The second theorem gives one deterministic single-tape Turing machine for all
such lists. The tape alphabet is zero, one and blank. The machine halts with a
Boolean answer in a number of steps bounded by a polynomial in the code length.
It returns true exactly for polycubes that admit an isohedral tiling.
-/

-- BEGIN SHARED DEFINITIONS
@[expose] public section
noncomputable section

namespace IsohedralPolycube

abbrev Axis := Fin 3
abbrev V := EuclideanSpace ℝ Axis
abbrev Z3 := Axis → ℤ
abbrev Rigid := V ≃ᵢ V

/-- The closed unit voxel centred at the integer point `c`. -/
def cube (c : Z3) : Set V := {x | ∀ k, |x k - (c k : ℝ)| ≤ 1 / 2}

/-- The mean of the voxel centres. -/
def centre (s : Finset Z3) : V := WithLp.toLp 2
  (fun k => (∑ c ∈ s, (c k : ℝ)) / (s.card : ℝ))

/-- The union of the closed voxels translated so its centroid is at the origin. -/
def shape (s : Finset Z3) : Set V := {x | ∃ c ∈ s, x + centre s ∈ cube c}

/-- The unit voxels share a square face. -/
def adjacent (a b : Z3) : Prop :=
  ∃ k : Axis, |a k - b k| = 1 ∧ ∀ j, j ≠ k → a j = b j

/-- A finite, nonempty set of voxel centres connected by face adjacency. -/
structure Polycube where
  cells : Finset Z3
  nonempty : cells.Nonempty
  connected : ∀ a b : {z // z ∈ cells},
    Relation.ReflTransGen (fun x y : {z // z ∈ cells} => adjacent x.1 y.1) a b

/-- The tiles cover Euclidean space and have pairwise disjoint interiors.
A symmetry of the whole tiling sends the base tile `P` to each tile. -/
def HasIsohedralTiling (P : Set V) : Prop :=
  ∃ (I : Type) (T : I → Set V) (base : I), T base = P ∧
    (∀ x, ∃ i, x ∈ T i) ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    ∀ i, ∃ (g : Rigid) (σ : Equiv.Perm I), σ base = i ∧ ∀ j, g '' T j = T (σ j)

/-- A binary input word. -/
abbrev Word := List Bool

/-- A transition halts with an answer or writes a symbol and moves the head.
The option type adds a blank symbol to the binary alphabet. -/
inductive Op (n : ℕ) where
  | halt (answer : Bool)
  | step (next : Fin (n + 1)) (symbol : Option Bool) (right : Bool)

/-- A deterministic single-tape machine with initial state zero. -/
structure Machine where
  n : ℕ
  rule : Fin (n + 1) → Option Bool → Op n

/-- The current cell and the cells to each side, with the nearest cells first. -/
structure Tape where
  left : List (Option Bool)
  here : Option Bool
  right : List (Option Bool)

def Tape.move (t : Tape) (sym : Option Bool) (right : Bool) : Tape :=
  if right then ⟨sym :: t.left, t.right.head?.join, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join, sym :: t.right⟩

/-- Run for the specified number of transitions, including the halting transition. -/
def Machine.run (m : Machine) : ℕ → Fin (m.n + 1) → Tape → Option Bool
  | 0, _, _ => none
  | k + 1, s, tape => match m.rule s tape.here with
    | .halt b => some b
    | .step t sym right => m.run k t (tape.move sym right)

def answer (m : Machine) (w : Word) (fuel : ℕ) :=
  m.run fuel 0 ⟨[], w.head?, w.tail.map some⟩

/-- The binary digits of a natural number, least significant first. -/
def bits (n : ℕ) : Word := if h : n = 0 then [] else decide (n % 2 = 1) :: bits (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- The unary digit count, a separator, then the digit word. -/
def natCode (n : ℕ) : Word :=
  let b := bits n
  List.replicate b.length true ++ [false] ++ b

def intCode (z : ℤ) : Word := [decide (z < 0)] ++ natCode z.natAbs

def voxelsCode (s : List Z3) : Word :=
  natCode s.length ++ s.flatMap fun z => intCode (z 0) ++ intCode (z 1) ++ intCode (z 2)

/-- A single machine and a polynomial clock recognize isohedral tiling existence
for duplicate-free voxel lists of nonempty, face-connected polycubes. -/
def PolynomialIsohedralRecognition : Prop :=
  ∃ (m : Machine) (C k : ℕ), ∀ (P : Polycube) (s : List Z3),
    s.Nodup → s.toFinset = P.cells → ∃ b,
      answer m (voxelsCode s) (C * ((voxelsCode s).length + 1)^k) = some b ∧
      (b = true ↔ HasIsohedralTiling (shape P.cells))

end IsohedralPolycube
end
end
-- END SHARED DEFINITIONS

@[expose] public section
namespace IsohedralPolycubeChallenge

open IsohedralPolycube

/-- The binary encoding determines the ordered list of voxel centres. -/
theorem voxelsCode_injective : Function.Injective voxelsCode := by
  sorry

/-- Winslow's Open Problem 3 for explicit voxel lists. -/
theorem polynomial_isohedral_recognition : PolynomialIsohedralRecognition := by
  sorry

end IsohedralPolycubeChallenge
