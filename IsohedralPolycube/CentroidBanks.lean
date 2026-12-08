module

public import IsohedralPolycube.ColumnSum
public import IsohedralPolycube.CoefficientTable

@[expose] public section

namespace IsohedralPolycube.CentroidBanks

open ColumnSum CarryTape

def part (negative : Bool) (z : ℤ) : ℕ := (if negative then -z else z).toNat

def inputs (s : List Z3) (j : Axis) (neg : Bool) := s.map fun a => part neg (a j)

def width (s : List Z3) := 2*(voxelsCode s).length+1

def bank (s : List Z3) (j : Axis) (negative : Bool) : Bank :=
  ColumnSum.operands (width s) 0 (inputs s j negative)

private theorem digit_bound (s : List Z3) (x : Z3) (hx : x ∈ s) (j : Axis) :
    (bits (x j).natAbs).length ≤ coordinateDigits s := by
  induction s with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ≤ ((bits (y 0).natAbs).length+(bits (y 1).natAbs).length+
      (bits (y 2).natAbs).length)+coordinateDigits ys
    rcases List.mem_cons.mp hx with rfl | hy
    · fin_cases j <;> omega
    · have h := ih hy; omega

private theorem individual (s : List Z3) (j : Axis) (neg : Bool) (a : ℕ) (ha : a ∈ inputs s j neg) :
    a < 2^(voxelsCode s).length := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have dg := digit_bound s x hx j
  have hl := voxelsCode_length s
  have mag := (bits_length_le_iff (x j).natAbs (voxelsCode s).length).mp (by omega)
  have le : part neg (x j) ≤ (x j).natAbs := by
    cases neg <;> cases eq : x j <;> simp [part]
  exact le.trans_lt mag

private theorem sum_bound (xs : List ℕ) (M : ℕ) (h : ∀ x ∈ xs, x ≤ M) : xs.sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add a b

theorem native_value (s : List Z3) (j : Axis) (neg : Bool) :
    value (total (bank s j neg)) = (inputs s j neg).sum := by
  let L := (voxelsCode s).length
  have large : 2^(width s) = (2^L * 2^L)*2 := by
    change 2^(2*L+1) = _
    rw [pow_succ,two_mul,pow_add]
  have fold := sum_bound (inputs s j neg) (2^L) (fun x hx => (individual s j neg x hx).le)
  have cnt : s.length < 2^L := by
    apply (bits_length_le_iff _ _).mp
    have := voxelsCode_length s
    dsimp only [L]; omega
  have hsmall : (inputs s j neg).sum < 2^(width s) := by
    rw [large]
    simp only [inputs,List.length_map] at fold
    have mult := Nat.mul_lt_mul_of_pos_right cnt (by positivity : 0 < 2^L)
    omega
  have fits : ∀ x ∈ 0::inputs s j neg, (bits x).length ≤ width s := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp [bits]
    · have sm := (bits_length_le_iff _ _).mpr (individual s j neg x h)
      unfold width
      omega
  simpa [bank,Nat.mod_eq_of_lt hsmall] using exact_of_naturals (width s) 0 (inputs s j neg) fits

theorem signed_total (s : List Z3) (j : Axis) :
    (value (total (bank s j false)) : ℤ) - (value (total (bank s j true)) : ℤ) =
      CoefficientTable.addRows s 0 j := by
  rw [native_value,native_value,CoefficientTable.addRows_correct]
  change ((inputs s j false).sum : ℤ) - ((inputs s j true).sum : ℤ) = 0 + (s.map fun z => z j).sum
  induction s with
  | nil => rfl
  | cons z zs ih =>
    have zi : (part false (z j) : ℤ) - (part true (z j) : ℤ) = z j := by
      cases eq : z j <;> simp [part]
    simp only [inputs,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    omega

/-- The transposed register bank for either sign has polynomial size in
the original binary input, including arbitrarily large signed coordinates. -/
theorem bank_size (s : List Z3) (j : Axis) (neg : Bool) :
    (encode (bank s j neg)).length ≤ 10*((voxelsCode s).length+1)^2 := by
  rw [bank_length]
  simp only [bank,ColumnSum.operands,inputs,List.length_map,(planes_size _ _).1,width]
  have hc := voxel_count_le_bits s
  have hs : s.length ≤ (voxelsCode s).length := by omega
  have hprod := Nat.mul_le_mul_left (2*(voxelsCode s).length+1)
    (show 2*(s.length+1)+1 ≤ 2*((voxelsCode s).length+1)+1 by omega)
  nlinarith

/-- The binary machine computes either sign component of any centroid
sum from its bit planes, with its time measured against the original
voxel-word length. It is uniform in the axis, sign and input width. -/
theorem centroid_adder :
    ∃ (m : Machine) (C d : ℕ), ∀ (s : List Z3) (j : Axis) (neg : Bool),
      ∃ k v w, k ≤ C*((voxelsCode s).length+1)^d ∧
        m.Writes 0 (.input (encode (bank s j neg))) k v ∧
        v.Agrees (.input w) ∧ value w = (inputs s j neg).sum := by
  obtain ⟨m,C,d,h⟩ := multiAdd_writer
  refine ⟨m,C*11^d,2*d,fun s j neg => ?_⟩
  obtain ⟨k,v,hk,hw,ha⟩ := h (bank s j neg)
  refine ⟨k,v,total (bank s j neg),hk.trans ?_,hw,ha,native_value s j neg⟩
  let X := (voxelsCode s).length+1
  have sz := bank_size s j neg
  have small : (encode (bank s j neg)).length+1 ≤ 11*X^2 := by
    change _ ≤ 10*X^2 at sz
    have : 1 ≤ X^2 := by dsimp [X]; positivity
    omega
  calc
    _ ≤ C*(11*X^2)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left small d)
    _ = _ := by rw [mul_pow,← pow_mul]; dsimp [X]; ring

end IsohedralPolycube.CentroidBanks
