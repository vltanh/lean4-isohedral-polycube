module

public import IsohedralPolycube.SymbolSweep

@[expose] public section

namespace IsohedralPolycube.DuplicateTape

open TwoWay

private def pairs (w : Word) : Word := w.flatMap fun b => [false,b]
private def framed (w : Word) := if w.isEmpty then [] else true::true::pairs w

private def framePair : FiniteSweep.Program Bool 4 := fun first b =>
  (false, if first then ⟨[true,true,false,b], Nat.le_refl 4⟩ else ⟨[false,b], by simp⟩)

private theorem prefix_good (w : Word) : FiniteSweep.eval framePair true w = framed w := by
  have usual (xs : Word) : FiniteSweep.eval framePair false xs = pairs xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [FiniteSweep.eval,framePair,pairs,ih]
  cases w with
  | nil => rfl
  | cons b bs => simp [FiniteSweep.eval,framePair,framed,pairs,usual]

private inductive Mode where
  | init | header | tag (last : Bool) | data (last : Bool)
  | westValue | westTag | skipHeader
  deriving Fintype

private def p : Program Mode
  | .init,some true => .go .header true none
  | .header,some true => .go (.tag false) true none
  | .tag last,some false => .go (.data last) true none
  | .data last,some b => .go (.tag last) true (some b)
  | .tag false,none => .go .westValue false none
  | .westValue,_ => .go .westTag false none
  | .westTag,some false => .go .westValue false none
  | .westTag,some true => .go .skipHeader true none
  | .skipHeader,some true => .go (.tag true) true none
  | _,_ => .stop

private theorem fwd (pass : Bool) (w l o : Word) (n : ℕ) (ans : Word)
    (tail : Run p (.tag pass) ((pairs w).reverse++l) [] (o++w) n ans) :
    Run p (.tag pass) l (pairs w) o (2*w.length+n) ans := by
  induction w generalizing l o with
  | nil => simpa [pairs] using tail
  | cons b bs ih =>
    have t := ih (b::false::l) (o++[b]) (by simpa [pairs,List.reverse_cons,List.append_assoc] using tail)
    have val := Run.right (p := p) (q := Mode.data pass) (q' := .tag pass) (b := b)
      (e := some b) (o := o) rfl t
    have tag := Run.right (p := p) (q := Mode.tag pass) (q' := .data pass) (b := false)
      (e := none) (o := o) rfl (by simpa using val)
    convert tag using 1 <;> simp [pairs] <;> omega

private def backPairs (w : Word) : Word := w.flatMap fun b => [b,false]
private theorem back_eq (w : Word) : (pairs w).reverse = backPairs w.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change ([false, b] ++ pairs bs).reverse = backPairs (b :: bs).reverse
    rw [List.reverse_append, ih, List.reverse_cons]
    simp [backPairs, List.flatMap_append]

private def westLeft (l : Word) := l.tail
private def westRight (l r : Word) := l.take 1 ++ r

private theorem back (w r o : Word) (n : ℕ) (ans : Word)
    (cont : Run p .westValue [true] (true::(backPairs w).reverse++r) o n ans) :
    let l := backPairs w ++ [true,true]
    Run p .westValue (westLeft l) (westRight l r) o (2*w.length+n) ans := by
  induction w generalizing r with
  | nil => simpa [backPairs,westLeft,westRight] using cont
  | cons b bs ih =>
    let t := backPairs bs++[true,true]
    obtain ⟨a,as,ht⟩ : ∃ a as, t=a::as := by
      cases h : backPairs bs with
      | nil => exact ⟨true,[true],by simp [t,h]⟩
      | cons a as => exact ⟨a,as++[true,true],by simp [t,h]⟩
    have tail := ih (false::b::r) (by simpa [backPairs,List.reverse_cons,List.append_assoc] using cont)
    change Run p .westValue (westLeft t) (westRight t (false::b::r)) o _ ans at tail
    rw [ht] at tail
    have tag := Run.left (p := p) (q := Mode.westTag) (q' := .westValue)
      (b := a) (e := none) (o := o) rfl (by simpa [westLeft,westRight] using tail)
    have val := Run.left (p := p) (q := Mode.westValue) (q' := .westTag)
      (b := false) (e := none) (o := o) rfl (by simpa using tag)
    change Run p .westValue (false::t) (b::r) o _ ans
    rw [ht]
    convert val using 1 <;> simp <;> omega

private theorem logical (w : Word) : ∃ n ≤ 6*w.length+6, Run p .init [] (framed w) [] n (w++w).reverse := by
  cases w with
  | nil => exact ⟨0,by decide,.stop rfl⟩
  | cons a xs =>
    let w := a::xs
    let u := (pairs w).reverse ++ [true,true]
    let ans := (w++w).reverse
    have done : Run p (.tag true) u [] (w++w) 0 ans := .stop rfl
    have pass := fwd true w [true,true] w 0 ans done
    have skip := Run.right (p := p) (q := Mode.skipHeader) (q' := .tag true) (e := none)
      (l := [true]) (b := true) (o := w) rfl (by simpa using pass)
    have tag := Run.right (p := p) (q := Mode.westTag) (q' := .skipHeader) (e := none)
      (l := []) (b := true) (o := w) rfl (by simpa using skip)
    have val := Run.left (p := p) (q := Mode.westValue) (q' := .westTag) (e := none)
      (b := true) (o := w) rfl (by simpa using tag)
    have rewind := back w.reverse [] w _ ans (by simpa [← back_eq] using val)
    change Run p .westValue (westLeft (backPairs w.reverse++[true,true]))
      (westRight (backPairs w.reverse++[true,true]) []) w _ ans at rewind
    rw [← back_eq] at rewind
    obtain ⟨b,l,hu⟩ : ∃ b l, u=b::l := by
      cases h : (pairs w).reverse with
      | nil => exact ⟨true,[true],by simp [u,h]⟩
      | cons b l => exact ⟨b,l++[true,true],by simp [u,h]⟩
    change Run p .westValue (westLeft u) (westRight u []) w _ ans at rewind
    rw [hu] at rewind
    have turn : Run p (.tag false) u [] w
        (2 * w.reverse.length + (2 * w.length + 1 + 1 + 1) + 1) ans := by
      rw [hu]
      exact Run.left (b := b) (e := none) rfl (by simpa [westLeft,westRight] using rewind)
    have first := fwd false w [true,true] [] _ ans (by simpa [u] using turn)
    have hh := Run.right (p := p) (q := Mode.header) (q' := .tag false) (e := none)
      (l := [true]) (b := true) (o := []) rfl (by simpa using first)
    have h := Run.right (p := p) (q := Mode.init) (q' := .header) (e := none)
      (l := []) (b := true) (o := []) rfl (by simpa using hh)
    refine ⟨_,?_,h⟩
    simp [w] <;> omega

theorem duplicate_writer : PolynomialWriter (id : Word → Word) (fun w => w++w) := by
  have a : PolynomialWriter (id : Word → Word) framed := by
    obtain ⟨m,C,d,h⟩ := FiniteSweep.writer framePair true
    exact ⟨m,C,d,fun w => by simpa only [prefix_good] using h w⟩
  have b : PolynomialWriter framed (fun w => (w++w).reverse) := by
    apply polynomialWriter_of_run p .init _ _ 6 1
    intro w
    obtain ⟨n,hn,h⟩ := logical w
    refine ⟨n,hn.trans ?_,h⟩
    have size : w.length ≤ (framed w).length := by
      have len (xs : Word) : (pairs xs).length=2*xs.length := by
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          change (pairs xs).length + 1 + 1 = 2 * (xs.length + 1)
          rw [ih]
          omega
      cases w with
      | nil => simp [framed]
      | cons a ws =>
        change (a :: ws).length ≤ (true :: true :: pairs (a :: ws)).length
        simp only [List.length_cons, len]
        omega
    simp <;> omega
  apply (a.comp b).comp
  obtain ⟨m,C,d,h⟩ := SweepMachine.reverse_writer
  exact ⟨m,C,d,fun w => by simpa using h (w++w).reverse⟩

end IsohedralPolycube.DuplicateTape
