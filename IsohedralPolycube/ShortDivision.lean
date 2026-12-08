module

public import IsohedralPolycube.CarryTape

@[expose] public section

namespace IsohedralPolycube.ShortDivision

open CarryTape

/-- Divide little-endian digits, processing the most significant digit
first on the return traversal. Each column requires one comparison and
at most one subtraction. The quotient keeps the input width. -/
def divide (d : ℕ) : Word → Word × ℕ
  | [] => ([],0)
  | b::bs =>
    let (qs,r) := divide d bs
    let t := 2*r + digit b
    if d ≤ t then (true::qs,t-d) else (false::qs,t)

/-- All intermediate remainders are below the divisor. Since the result
holds for every suffix, every trial value is strictly below twice the
divisor, including at the most and least significant columns. -/
theorem divide_spec (d : ℕ) (hd : 0 < d) (bs : Word) :
    let (qs,r) := divide d bs
    qs.length = bs.length ∧ r < d ∧ value bs = d*value qs+r := by
  induction bs with
  | nil => exact ⟨rfl,hd,by simp [value]⟩
  | cons b bs ih =>
    rcases eq : divide d bs with ⟨qs,r⟩
    rw [eq] at ih
    obtain ⟨hl,hr,hv⟩ := ih
    have db : digit b ≤ 1 := by cases b <;> decide
    rw [divide,eq]
    dsimp only
    split <;> rename_i h
    · have sub : 2*r+digit b-d+d = 2*r+digit b := Nat.sub_add_cancel h
      refine ⟨by simp [hl],by omega,?_⟩
      simp only [value,digit,if_true] at ⊢
      change _+2*value bs = d*(1+2*value qs) + (2*r+digit b-d)
      rw [hv]
      nlinarith [sub]
    · refine ⟨by simp [hl],by omega,?_⟩
      change digit b+2*value bs = d*(0+2*value qs)+(2*r+digit b)
      rw [hv]
      ring

private theorem remainder (d : ℕ) (hd : 0 < d) (bs : Word) :
    (divide d bs).2 = value bs % d := by
  rcases eq : divide d bs with ⟨q,r⟩
  have h := divide_spec d hd bs
  rw [eq] at h
  obtain ⟨_,hr,hv⟩ := h
  change r = _
  calc
    r = (d*value q + r)%d := by simp [Nat.add_mod,Nat.mod_eq_of_lt hr]
    _ = _ := congrArg (·%d) hv.symm

/-- Only the voxel count d and a remainder smaller than d enter the gcd.
The possibly much wider input magnitude is scanned twice. -/
def fields (z : ℤ) (d : ℕ) : ℤ × ℕ :=
  if d=0 then (0,1) else
    let w := bits z.natAbs
    let g := d.gcd (divide d w).2
    (z.sign * (value (divide g w).1 : ℤ),d/g)

theorem fields_correct (z : ℤ) (d : ℕ) :
    fields z d = ((mkRat z d).num,(mkRat z d).den) := by
  by_cases hz : d=0
  · simp [fields,hz,Rat.num_mkRat,Rat.den_mkRat]
  have hd := Nat.pos_of_ne_zero hz
  let w := bits z.natAbs
  let g := d.gcd (divide d w).2
  have hg : g = d.gcd z.natAbs := by
    change Nat.gcd d (divide d w).2 = _
    calc
      _ = ((divide d w).2).gcd d := Nat.gcd_comm _ _
      _ = (z.natAbs%d).gcd d := by rw [remainder d hd w,show value w=z.natAbs from bits_value _]
      _ = _ := (Nat.gcd_rec d z.natAbs).symm
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hd
  have hdiv : g ∣ z.natAbs := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have rem : (divide g w).2 = 0 := by
    rw [remainder g hgpos w,show value w = z.natAbs from bits_value _,Nat.mod_eq_zero_of_dvd hdiv]
  have rep : z.natAbs = g*value (divide g w).1 := by
    have h := divide_spec g hgpos w
    rcases e : divide g w with ⟨q,r⟩
    rw [e] at h rem
    simpa [w,bits_value,show r=0 from rem] using h.2.2
  have imul : z = (z.sign*(value (divide g w).1 : ℤ))*(g:ℤ) := by
    calc
      z = z.sign*(z.natAbs : ℤ) := (Int.sign_mul_natAbs _).symm
      _ = _ := by rw [rep,Nat.cast_mul]; ring
  have quot : z/(g:ℤ) = z.sign*(value (divide g w).1 : ℤ) := by
    exact Int.ediv_eq_of_eq_mul_left (by exact_mod_cast hgpos.ne') imul
  rw [Rat.num_mkRat,Rat.den_mkRat,if_neg hz,if_neg hz,← hg,quot]
  simp [fields,hz,w,g]

/-- Build a canonical rational directly from the reduced fields, reusing
the denominator and coprimality proofs of the equal canonical pair. -/
def rational (z : ℤ) (d : ℕ) : ℚ :=
  ⟨(fields z d).1,(fields z d).2,
    by rw [fields_correct]; exact (mkRat z d).den_nz,
    by rw [fields_correct]; exact (mkRat z d).reduced⟩

theorem rational_correct (z : ℤ) (d : ℕ) : rational z d = mkRat z d := by
  apply Rat.ext
  · exact congrArg Prod.fst (fields_correct z d)
  · exact congrArg Prod.snd (fields_correct z d)

end IsohedralPolycube.ShortDivision
