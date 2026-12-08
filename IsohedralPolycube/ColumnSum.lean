module

public import IsohedralPolycube.SweepMachine
public import IsohedralPolycube.CarryTape
public import IsohedralPolycube.VoxelTapeReader

@[expose] public section

namespace IsohedralPolycube.ColumnSum

open CarryTape SweepMachine

/-- A fixed-width binary register bank, in order of increasing bit
significance. Each of its columns carries one bit of every operand. -/
structure Bank where
  extra : ℕ
  planes : List Word
  widthEq : ∀ w ∈ planes, w.length = extra+1

def encode (b : Bank) :=
  List.replicate (b.extra+1) true ++ false :: b.planes.flatMap VoxelTape.digits

private def mergePair (c : Bool) : Word → Word × Bool
  | a::b::rest => (parity a b c :: rest,carry a b c)
  | w => (w,c)

private def merge (c : Bool) : List Word → List Word × Bool
  | [] => ([],c)
  | x::xs =>
    let t := mergePair c x
    let r := merge t.2 xs
    (t.1 :: r.1, r.2)

private theorem merge_width (n : ℕ) (xs : List Word)
    (wid : ∀ x ∈ xs, x.length = n+2) (c : Bool) :
    ∀ y ∈ (merge c xs).1, y.length = n+1 := by
  induction xs generalizing c with
  | nil => simp [merge]
  | cons x xs ih =>
    have hx := wid x (by simp)
    have htail := ih (fun y hy => wid y (by simp [hy]))
    obtain ⟨a,b,r,rfl⟩ : ∃ a b r, x=a::b::r := by
      cases x with
      | nil => simp at hx
      | cons a r => cases r with
        | nil => simp at hx
        | cons b r => exact ⟨a,b,r,rfl⟩
    simp only [merge,mergePair,List.mem_cons]
    intro y hy
    rcases hy with rfl | hy
    · simp only [List.length_cons] at hx ⊢; omega
    · exact htail _ _ hy

private def reduce (n : ℕ) (xs : List Word) (h : ∀ x ∈ xs, x.length=(n+1)+1) : Bank :=
  ⟨n,(merge false xs).1,merge_width n xs h false⟩

private def one (xs : List Word) : Word := xs.flatMap fun x => x.take 1

@[no_expose] def next : Bank → Sum Bank Word
  | ⟨0,xs,_⟩ => .inr (one xs)
  | ⟨n+1,xs,h⟩ => .inl (reduce n xs h)

@[no_expose] def total : Bank → Word
  | ⟨0,xs,_⟩ => one xs
  | ⟨n+1,xs,h⟩ => total (reduce n xs h)
termination_by b => b.extra
decreasing_by exact Nat.lt_succ_self _

private inductive Mode where
  | header | choose | count
  | oneTag | oneBit
  | fstTag (c : Bool) | fstBit (c : Bool) | sndTag (c a : Bool) | sndBit (c a : Bool)
  | restTag (c : Bool) | restBit (c : Bool)
  deriving Fintype

private def silent (s : Mode) : Edit Mode := ⟨s,none,none⟩
private def emit (s : Mode) (b : Bool) : Edit Mode := ⟨s,some b,none⟩

private def code : SweepMachine.Program Mode
  | .header,_ => silent .choose
  | .choose,false => emit .oneTag true
  | .choose,true => ⟨.count,some false,some true⟩
  | .count,true => emit .count true
  | .count,false => emit (.fstTag false) false
  | .oneTag,false => silent .oneBit
  | .oneTag,true => silent .oneTag
  | .oneBit,b => emit .oneTag b
  | .fstTag c,_ => silent (.fstBit c)
  | .fstBit c,a => silent (.sndTag c a)
  | .sndTag c a,_ => silent (.sndBit c a)
  | .sndBit c a,b => ⟨.restTag (carry a b c),some false,some (parity a b c)⟩
  | .restTag c,false => emit (.restBit c) false
  | .restTag c,true => emit (.fstTag c) true
  | .restBit c,b => emit (.restTag c) b

private theorem copy_tail (c : Bool) (w suffix : Word) :
    sweep code (.restTag c) (VoxelTape.digits w ++ suffix) =
    VoxelTape.digits w ++ sweep code (.fstTag c) suffix := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [VoxelTape.digits,sweep,code,emit,ih]

private theorem sweep_planes (n : ℕ) (xs : List Word)
    (wid : ∀ x ∈ xs, x.length=n+2) (c : Bool) :
    sweep code (.fstTag c) (xs.flatMap VoxelTape.digits) =
    ((merge c xs).1.flatMap VoxelTape.digits) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have hx := wid x (by simp)
    have htail := ih (fun y hy => wid y (by simp [hy]))
    obtain ⟨a,b,r,rfl⟩ : ∃ a b r, x=a::b::r := by
      cases x with
      | nil => simp at hx
      | cons a r => cases r with
        | nil => simp at hx
        | cons b r => exact ⟨a,b,r,rfl⟩
    simp [List.flatMap_cons,VoxelTape.digits,sweep,code,silent,merge,mergePair,copy_tail,htail]

private theorem sweep_one (xs : List Word) (wid : ∀ x ∈ xs, x.length=1) :
    sweep code .oneTag (xs.flatMap VoxelTape.digits) = one xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := wid x (by simp)
    obtain ⟨a,rfl⟩ : ∃ a, x=[a] := List.length_eq_one_iff.mp hx
    have h := ih (fun y hy => wid y (by simp [hy]))
    simpa [List.flatMap_cons,one,VoxelTape.digits,sweep,code,silent,emit] using h

private theorem count (n : ℕ) (rest : Word) :
    sweep code .count (List.replicate n true ++ false :: rest) =
      List.replicate n true ++ false :: sweep code (.fstTag false) rest := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,sweep,code,emit,ih]

private theorem instruction (b : Bank) :
    sweep code .header (encode b) = BoundedLoop.packet encode (next b) := by
  rcases b with ⟨n,ps,wid⟩
  cases n with
  | zero => simpa [encode,next,BoundedLoop.packet,sweep,code,silent,emit] using sweep_one ps wid
  | succ n =>
    have h := sweep_planes n ps wid false
    simpa [encode,next,reduce,BoundedLoop.packet,List.replicate_succ,sweep,code,silent,emit,count] using h

private theorem plane_count (xs : List Word) (c : Bool) : (merge c xs).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [merge,ih]

private theorem digits_len (w : Word) : (VoxelTape.digits w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [VoxelTape.digits,ih]; omega

theorem bank_length (b : Bank) : (encode b).length =
    b.extra+2+b.planes.length*(2*(b.extra+1)+1) := by
  rcases b with ⟨n,xs,wid⟩
  have h : (xs.flatMap VoxelTape.digits).length = xs.length*(2*(n+1)+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hb := wid x (by simp)
      have ht := ih (fun y hy => wid y (by simp [hy]))
      simp [List.flatMap_cons,digits_len,hb,ht,Nat.succ_mul,Nat.add_comm]
  simp [encode,h]; omega

private theorem reduced_size (n xs h) : (encode (reduce n xs h)).length ≤
    (encode (Bank.mk (n+1) xs h)).length := by
  rw [bank_length,bank_length]
  dsimp only [reduce]
  rw [plane_count]
  gcongr <;> omega

private theorem path (b : Bank) (room : ℕ) (size : (encode b).length ≤ room) :
    BoundedLoop.Path encode next room b (b.extra+1) (total b) := by
  rcases b with ⟨n,xs,wid⟩
  induction n generalizing xs with
  | zero => exact .done size (by simp [next, total])
  | succ n ih =>
    rw [total]
    apply BoundedLoop.Path.more (next := next) size (show next _ = .inl (reduce n xs wid) from rfl)
    exact ih (merge false xs).1 (merge_width n xs wid false) ((reduced_size n xs wid).trans size)

/-- A complete finite binary machine repeatedly merges the first two
operand rows. The source width may be arbitrary and the operand count is
data. Each sweep carries a single bit across the columns. -/
theorem multiAdd_writer : PolynomialWriter encode total := by
  apply SweepMachine.bounded_program code .header encode next id total 1 1 1 1 instruction
  intro b
  refine ⟨b.extra+1,?_,path b _ (by simp)⟩
  simp [bank_length] <;> omega

/-- Mathematical weight of all stored bits, including all operands in a
column. The first column has place value one. -/
def weight : List Word → ℕ
  | [] => 0
  | w::ws => (w.map digit).sum + 2*weight ws

private theorem merge_weight (n : ℕ) (xs : List Word) (w : ∀ x ∈ xs, x.length=n+2) (c : Bool) :
    weight (merge c xs).1 + 2^xs.length*digit (merge c xs).2 = weight xs + digit c := by
  induction xs generalizing c with
  | nil => simp [weight,merge]
  | cons x xs ih =>
    have hx := w x (by simp)
    have tail := ih (fun y hy => w y (by simp [hy]))
    obtain ⟨a,b,r,rfl⟩ : ∃ a b r, x=a::b::r := by
      cases x with
      | nil => simp at hx
      | cons a r => cases r with
        | nil => simp at hx
        | cons b r => exact ⟨a,b,r,rfl⟩
    have ei : digit (parity a b c) + 2*digit (carry a b c) = digit a+digit b+digit c := by
      cases a <;> cases b <;> cases c <;> decide
    specialize tail (carry a b c)
    simp only [merge,mergePair,weight,List.map_cons,List.sum_cons,List.length_cons,pow_succ]
    nlinarith [tail,ei]

private theorem one_value (xs : List Word) (wid : ∀ x ∈ xs, x.length=1) :
    value (one xs) = weight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (wid x (by simp))
    have h := ih (fun y hy => wid y (by simp [hy]))
    simpa [one,weight,value,List.flatMap_cons] using congrArg (fun n => digit a+2*n) h

theorem total_correct (b : Bank) :
    value (total b) % 2^b.planes.length = weight b.planes % 2^b.planes.length := by
  rcases b with ⟨n,xs,wid⟩
  induction n generalizing xs with
  | zero => rw [total,one_value xs wid]
  | succ n ih =>
    rw [total]
    change value (total (reduce n xs wid)) % 2^xs.length = _
    have hreduce := ih (merge false xs).1 (merge_width n xs wid false)
    change value (total (reduce n xs wid)) % 2^(merge false xs).1.length =
      weight (merge false xs).1 % 2^(merge false xs).1.length at hreduce
    rw [plane_count] at hreduce
    rw [hreduce]
    have h := merge_weight n xs wid false
    change _ + _ = weight xs + 0 at h
    rw [Nat.add_zero] at h
    conv_rhs => rw [← h]
    simp [Nat.add_mod]

theorem total_length (b : Bank) : (total b).length = b.planes.length := by
  rcases b with ⟨n,xs,wid⟩
  induction n generalizing xs with
  | zero =>
    rw [total]
    change (one xs).length = xs.length
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (wid x (by simp))
      have h := ih (fun y hy => wid y (by simp [hy]))
      simpa [one,List.flatMap_cons] using congrArg Nat.succ h
  | succ n ih =>
    rw [total]
    change (total (reduce n xs wid)).length = _
    exact (ih (merge false xs).1 (merge_width n xs wid false)).trans (plane_count xs false)

private theorem value_lt (w : Word) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [value, pow_succ, digit] <;> omega

/-- Form bit columns from ordinary little-endian operands, zero-padding
every short operand. Only the first width bits are used. -/
def planes : ℕ → List Word → List Word
  | 0,_ => []
  | n+1,ws => (ws.map fun w => w.head?.getD false) :: planes n (ws.map List.tail)

theorem planes_size (n : ℕ) (ws : List Word) :
    (planes n ws).length = n ∧ ∀ p ∈ planes n ws, p.length = ws.length := by
  induction n generalizing ws with
  | zero => simp [planes]
  | succ n ih =>
    obtain ⟨len,hw⟩ := ih (ws.map List.tail)
    constructor
    · simp [planes,len]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · simp
      · simpa using hw _ h

private theorem heads_tails (ws : List Word) :
    ((ws.map (fun w => w.head?.getD false)).map digit).sum +
      2*((ws.map List.tail).map value).sum = (ws.map value).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w <;> simp [value, digit] at * <;> omega

private theorem planes_weight (n : ℕ) (ws : List Word) (width : ∀ w ∈ ws, w.length ≤ n) :
    weight (planes n ws) = (ws.map value).sum := by
  induction n generalizing ws with
  | zero =>
    have h : (ws.map value).sum = 0 := by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        have eq : w = [] := List.length_eq_zero_iff.mp (by have := width w (by simp); omega)
        have ht := ih (fun y hy => width y (by simp [hy]))
        simp [eq,value,ht]
    simpa [planes,weight] using h.symm
  | succ n ih =>
    have fit : ∀ w ∈ ws.map List.tail, w.length ≤ n := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have h := width v hv
      simp only [List.length_tail]
      omega
    simpa only [planes,weight,ih _ fit] using heads_tails ws

def operands (n : ℕ) (z : ℕ) (zs : List ℕ) : Bank :=
  let ws := (z::zs).map bits
  ⟨zs.length,planes n ws,fun p hp => by simpa [ws] using (planes_size n ws).2 p hp⟩

/-- The result equals addition of the original natural operands at the
specified width. With enough bits for the sum, the remainder is redundant. -/
theorem total_of_naturals (width z : ℕ) (zs : List ℕ)
    (fits : ∀ a ∈ z::zs, (bits a).length ≤ width) :
    value (total (operands width z zs)) % 2^width = (z+zs.sum) % 2^width := by
  let ws := (z::zs).map bits
  have h := total_correct (operands width z zs)
  have fit : ∀ w ∈ ws, w.length ≤ width := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact fits _ ha
  have weightEq : weight (planes width ws) = z+zs.sum := by
    rw [planes_weight _ _ fit]
    simp [ws,List.map_map,Function.comp_def,bits_value]
  change value (total (operands width z zs)) % 2^(planes width ws).length =
    weight (planes width ws) % 2^(planes width ws).length at h
  rwa [(planes_size width ws).1, weightEq] at h

theorem exact_of_naturals (width z : ℕ) (zs : List ℕ)
    (fits : ∀ a ∈ z::zs, (bits a).length ≤ width) :
    value (total (operands width z zs)) = (z+zs.sum) % 2^width := by
  have h := value_lt (total (operands width z zs))
  rw [total_length] at h
  change value _ < 2^(planes width ((z::zs).map bits)).length at h
  rw [(planes_size _ _).1] at h
  simpa [Nat.mod_eq_of_lt h] using total_of_naturals width z zs fits

/-- A single machine reads any bank and writes the exact modular sum.
The time, physical tape contents, word width and arithmetic value refer
to the same final trajectory. -/
theorem multiAdd_correct_writer :
    ∃ (m : Machine) (C d : ℕ), ∀ b : Bank, ∃ k v w, k ≤ C*((encode b).length+1)^d ∧
      m.Writes 0 (.input (encode b)) k v ∧ v.Agrees (.input w) ∧
      w.length=b.planes.length ∧ value w=weight b.planes % 2^b.planes.length := by
  obtain ⟨m,C,d,h⟩ := multiAdd_writer
  refine ⟨m,C,d,fun b => ?_⟩
  obtain ⟨k,v,hk,hw,ha⟩ := h b
  have sm := value_lt (total b)
  rw [total_length] at sm
  exact ⟨k,v,total b,hk,hw,ha,total_length b,by simpa [Nat.mod_eq_of_lt sm] using total_correct b⟩

end IsohedralPolycube.ColumnSum
