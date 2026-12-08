module

public import IsohedralPolycube.TwoWayTape

@[expose] public section

namespace IsohedralPolycube.FieldTape

open TwoWay Search

/-- Events of the preorder syntax traversal. Integer fields contain their
ordinary little-endian bits, stored once without a unary length field. -/
inductive Event where
  | bit (value : Bool)
  | number (digits : Word)
  deriving DecidableEq

def Event.render : Event → Word
  | .bit b => [b]
  | .number ds => List.replicate ds.length true ++ false :: ds

def pairs (xs : Word) : Word := xs.flatMap fun b => [false,b]
private def backPairs (xs : Word) : Word := xs.flatMap fun b => [b,false]

/-- Two-bit tokens distinguish data bits 00/01, field start 10 and field
end 11. Events and field digits are traversed backwards so writing on
the left end of the binary tape produces the ordinary prefix order. -/
def Event.source : Event → Word
  | .bit b => [false,b]
  | .number ds => [true,false] ++ pairs ds.reverse ++ [true,true]

def source (events : List Event) : Word := events.reverse.flatMap Event.source

def rendered (events : List Event) : Word := events.flatMap Event.render

private inductive Mode where
  | top | literal | startValue | payload | digit | backValue | backTag
  | skipStart | skipTag | skipValue | skipEnd
  deriving DecidableEq

private instance : Fintype Mode :=
  ⟨{.top, .literal, .startValue, .payload, .digit, .backValue, .backTag,
    .skipStart, .skipTag, .skipValue, .skipEnd}, by
    intro state
    cases state <;> simp⟩

private def program : Program Mode
  | .top,none => .stop
  | .top,some false => .go .literal true none
  | .top,some true => .go .startValue true none
  | .literal,some b => .go .top true (some b)
  | .startValue,some false => .go .payload true none
  | .payload,some false => .go .digit true none
  | .payload,some true => .go .backValue false (some false)
  | .digit,some b => .go .payload true (some b)
  | .backValue,some _ => .go .backTag false none
  | .backTag,some false => .go .backValue false (some true)
  | .backTag,some true => .go .skipStart true none
  | .skipStart,some false => .go .skipTag true none
  | .skipTag,some false => .go .skipValue true none
  | .skipTag,some true => .go .skipEnd true none
  | .skipValue,some _ => .go .skipTag true none
  | .skipEnd,some true => .go .top true none
  | _,_ => .stop

private structure Cursor where
  mode : Mode
  left : Word
  right : Word

/-- A segment of a two-way execution that can be followed by any continuation. -/
private def Segment (a b : Cursor) (n : ℕ) (e : Word) : Prop :=
  ∀ (o : Word) (k : ℕ) (w : Word),
    Run program b.mode b.left b.right (o++e) k w →
    Run program a.mode a.left a.right o (n+k) w

private theorem Segment.refl (a : Cursor) : Segment a a 0 [] := by
  intro o k w h
  simpa using h

private theorem Segment.right (q q' : Mode) (l r : Word) (b : Bool) (e : Option Bool)
    (h : program q (some b) = .go q' true e) :
    Segment ⟨q,l,b::r⟩ ⟨q',b::l,r⟩ 1 e.toList := by
  intro o k w tail
  simpa [Nat.add_comm] using Run.right h tail

private theorem Segment.left (q q' : Mode) (l r : Word) (b : Bool) (e : Option Bool)
    (h : program q r.head? = .go q' false e) :
    Segment ⟨q,b::l,r⟩ ⟨q',l,b::r⟩ 1 e.toList := by
  intro o k w tail
  simpa [Nat.add_comm] using Run.left h tail

private theorem Segment.append {a b c n m x y}
    (h : Segment a b n x) (j : Segment b c m y) : Segment a c (n+m) (x++y) := by
  intro o k w tail
  have jt := j (o++x) k w (by simpa [List.append_assoc] using tail)
  simpa [Nat.add_assoc] using h o (m+k) w jt

private def west (mode : Mode) (l r : Word) : Cursor :=
  ⟨mode,l.tail,l.take 1 ++ r⟩

private theorem revPairs (xs : Word) : (pairs xs).reverse = backPairs xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (false::b::pairs xs).reverse = _
    simp [List.reverse_cons,ih,backPairs,List.flatMap_append,List.append_assoc]

/-- First pass over the stored payload emits its bits in scan order. -/
private theorem payload (xs l r : Word) :
    Segment ⟨.payload,l,pairs xs ++ r⟩ ⟨.payload,(pairs xs).reverse ++ l,r⟩ (2*xs.length) xs := by
  induction xs generalizing l with
  | nil => exact Segment.refl _
  | cons b xs ih =>
    let tail := pairs xs ++ r
    have m := Segment.right .payload .digit l (b::tail) false none rfl
    have v := Segment.right .digit .payload (false::l) tail b (some b) rfl
    have s := (m.append v).append (ih (b::false::l))
    simpa [pairs,tail,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm] using s

/-- The backward pass emits one width bit per digit. The pair 10 at the
left field boundary is distinguishable from every stored digit. -/
private theorem backward (xs l r : Word) :
    Segment (west .backValue (backPairs xs ++ false::true::l) r)
      (west .backValue (false::true::l) ((backPairs xs).reverse ++ r))
      (2*xs.length) (List.replicate xs.length true) := by
  induction xs generalizing r with
  | nil => exact Segment.refl _
  | cons b xs ih =>
    let tail := backPairs xs ++ false::true::l
    have m := Segment.left .backValue .backTag tail (b::r) false none rfl
    have n : Segment ⟨.backTag,tail,false::b::r⟩ (west .backValue tail (false::b::r)) 1 [true] := by
      obtain ⟨t,ts,ht⟩ : ∃ t ts, tail = t::ts := by
        cases e : backPairs xs with
        | nil => exact ⟨false,true::l,by simp [tail,e]⟩
        | cons a as => exact ⟨a,as ++ false::true::l,by simp [tail,e]⟩
      rw [ht]
      exact Segment.left _ _ ts _ t (some true) rfl
    have path := (m.append n).append (ih (false::b::r))
    simpa [tail,backPairs,west,List.reverse_cons,List.append_assoc,List.replicate_succ,
      Nat.mul_succ,Nat.add_comm] using path

/-- Final pass puts the head at the next event after a backward width scan. -/
private theorem skip (xs l r : Word) :
    Segment ⟨.skipTag,l,pairs xs ++ r⟩ ⟨.skipTag,(pairs xs).reverse ++ l,r⟩
      (2*xs.length) [] := by
  induction xs generalizing l with
  | nil => exact Segment.refl _
  | cons b xs ih =>
    let tail := pairs xs ++ r
    have m := Segment.right .skipTag .skipValue l (b::tail) false none rfl
    have v := Segment.right .skipValue .skipTag (false::l) tail b none rfl
    have s := (m.append v).append (ih (b::false::l))
    simpa [pairs,tail,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm] using s

private def ticks : Event → ℕ
  | .bit _ => 2
  | .number ds => 8+6*ds.length

private theorem oneEvent (e : Event) (l r : Word) :
    Segment ⟨.top,l,e.source ++ r⟩ ⟨.top,e.source.reverse ++ l,r⟩ (ticks e) e.render.reverse := by
  cases e with
  | bit b =>
    exact (Segment.right .top .literal l (b::r) false none rfl).append
      (Segment.right .literal .top (false::l) r b (some b) rfl)
  | number ds =>
    let xs := ds.reverse
    let R := true::true::r
    let L := false::true::l
    let V := (pairs xs).reverse ++ L
    let rest := pairs xs ++ R
    have a := Segment.right .top .startValue l (false::rest) true none rfl
    have b := Segment.right .startValue .payload (true::l) rest false none rfl
    have c := payload xs L R
    have d : Segment ⟨.payload,V,R⟩ (west .backValue V R) 1 [false] := by
      obtain ⟨v,vs,hv⟩ : ∃ v vs, V=v::vs := by
        cases eq : (pairs xs).reverse with
        | nil => exact ⟨false,true::l,by simp [V,L,eq]⟩
        | cons v vs => exact ⟨v,vs++L,by simp [V,eq]⟩
      rw [hv]
      exact Segment.left _ _ vs R v (some false) rfl
    have f : Segment (west .backValue V R) (west .backValue L rest)
        (2*xs.length) (List.replicate xs.length true) := by
      have h := backward xs.reverse l R
      simpa [V,L,rest,← revPairs] using h
    have g := Segment.left .backValue .backTag l (false::rest) true none rfl
    have h := Segment.right .backTag .skipStart l (false::rest) true none rfl
    have i := Segment.right .skipStart .skipTag (true::l) rest false none rfl
    have j := skip xs L R
    have k := Segment.right .skipTag .skipEnd V (true::r) true none rfl
    have m := Segment.right .skipEnd .top (true::V) r true none rfl
    have all := (((((((((a.append b).append c).append d).append f).append g).append h).append i).append j).append k).append m
    convert all using 1 <;> simp [Event.source,Event.render,ticks,xs,L,R,V,rest,
      List.reverse_cons,List.reverse_append,List.append_assoc] <;> omega

private theorem pairLength (xs : Word) : (pairs xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => change (pairs xs).length+1+1 = 2*(xs.length+1); omega

private theorem tickBound (e : Event) : ticks e ≤ 3*e.source.length := by
  cases e with
  | bit b => cases b <;> decide
  | number ds => simp [ticks,Event.source,pairLength]; omega

private def cost (events : List Event) := (events.map ticks).sum

private theorem listBound (events : List Event) : cost events ≤ 3*(events.flatMap Event.source).length := by
  induction events with
  | nil => simp [cost]
  | cons a es ih =>
    have h := tickBound a
    simp only [cost,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
    omega

private theorem allEvents (events : List Event) (l r : Word) :
    let data := events.flatMap Event.source
    Segment ⟨.top,l,data++r⟩ ⟨.top,data.reverse++l,r⟩ (cost events)
      (events.flatMap fun e => e.render.reverse) := by
  induction events generalizing l with
  | nil => exact Segment.refl _
  | cons e es ih =>
    have h := oneEvent e l (es.flatMap Event.source++r)
    have s := h.append (ih (e.source.reverse++l))
    simpa [List.flatMap_cons,List.reverse_append,List.append_assoc,cost] using s

private theorem reversed_render (events : List Event) :
    (events.reverse.flatMap fun e => e.render.reverse) = (rendered events).reverse := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih,rendered,List.reverse_append]

private theorem event_execution (es : List Event) :
    ∃ k ≤ 3*(source es).length, Run program .top [] (source es) [] k (rendered es) := by
  let cost' := cost es.reverse
  refine ⟨cost',listBound es.reverse,?_⟩
  have h := allEvents es.reverse [] []
  have finish : Run program .top (source es).reverse [] (rendered es).reverse 0 (rendered es) := by
    simpa using (Run.stop (q := Mode.top) (l := (source es).reverse) (o := (rendered es).reverse)
      (p := program) rfl)
  have result := h [] 0 (rendered es) (by simpa [source,reversed_render] using finish)
  simpa [source,cost',reversed_render] using result

/-- A single binary Turing machine turns any event tape with one copy of
each digit into the rendered prefix word. It takes at most 24(L+1)²
ordinary read/write/move transitions on an L-bit input. -/
theorem event_writer_quadratic :
    ∃ m : Machine, ∀ es : List Event, ∃ k t, k ≤ 24*((source es).length+1)^2 ∧
      m.Writes 0 (.input (source es)) k t ∧ t.Agrees (.input (rendered es)) := by
  obtain ⟨m,sim⟩ := singleTape_of_run program .top
  refine ⟨m,fun es => ?_⟩
  obtain ⟨k,hk,run⟩ := event_execution es
  obtain ⟨j,hj,t,steps,out⟩ := sim _ _ k run
  refine ⟨j,t,hj.trans ?_,steps,out⟩
  let L := (source es).length
  change k ≤ 3*L at hk
  calc
    (2*(L+k)+6)*(k+1) ≤ (8*(L+1))*(3*(L+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by dsimp [L]; ring

theorem event_writer : PolynomialWriter source rendered := by
  obtain ⟨m,hm⟩ := event_writer_quadratic
  exact ⟨m,24,2,hm⟩

/-- Emit the preorder syntax tags and the digit fields. All natural fields
carry their little-endian binary digits, including zero. -/
def termEvents : Term → List Event
  | .var i => [.bit false,.bit false,.number (bits i)]
  | .const r => [.bit false,.bit true,.bit (decide (r.num<0)),
      .number (bits r.num.natAbs),.number (bits r.den)]
  | .add a b => [.bit true,.bit false] ++ termEvents a ++ termEvents b
  | .mul a b => [.bit true,.bit true] ++ termEvents a ++ termEvents b

def formulaEvents : Formula → List Event
  | .bot => [.number (bits 0)]
  | .eq a b => [.number (bits 1)] ++ termEvents a ++ termEvents b
  | .le a b => [.number (bits 2)] ++ termEvents a ++ termEvents b
  | .neg f => [.number (bits 3)] ++ formulaEvents f
  | .conj a b => [.number (bits 4)] ++ formulaEvents a ++ formulaEvents b
  | .disj a b => [.number (bits 5)] ++ formulaEvents a ++ formulaEvents b
  | .ex i f => [.number (bits 6),.number (bits i)] ++ formulaEvents f

@[simp] private theorem rendered_append (a b : List Event) : rendered (a++b) = rendered a ++ rendered b := by
  simp [rendered,List.flatMap_append]

@[simp] private theorem rendered_cons (a : Event) (es : List Event) :
    rendered (a::es) = a.render ++ rendered es := rfl

@[simp] private theorem rendered_nil : rendered [] = [] := rfl

private theorem term_correct (t : Term) : rendered (termEvents t) = termCode t := by
  induction t <;> simp [termEvents,termCode,Event.render,natCode,intCode,List.append_assoc, *]

private theorem syntax_correct (f : Formula) : rendered (formulaEvents f) = formulaCode f := by
  induction f <;> simp [formulaEvents,formulaCode,Event.render,natCode,term_correct,List.append_assoc, *]

def treeTape (f : Formula) : Word := source (formulaEvents f)

private theorem source_length_each (e : Event) : e.source.length ≤ 4*e.render.length := by
  cases e with
  | bit b => cases b <;> decide
  | number ds => simp [Event.source,Event.render,pairLength]; omega

private theorem sourceConsBound (events : List Event) :
    (events.flatMap Event.source).length ≤ 4*(rendered events).length := by
  induction events with
  | nil => simp
  | cons e es ih =>
    have h := source_length_each e
    simp only [List.flatMap_cons,List.length_append,rendered_cons]
    omega

private theorem flatMap_reverse_length (events : List Event) :
    (events.reverse.flatMap Event.source).length = (events.flatMap Event.source).length := by
  induction events with
  | nil => rfl
  | cons e es ih => simp [List.reverse_cons,List.flatMap_append,ih,Nat.add_comm]

theorem treeTape_length (f : Formula) : (treeTape f).length ≤ 4*(formulaCode f).length := by
  unfold treeTape source
  rw [flatMap_reverse_length,← syntax_correct]
  exact sourceConsBound _

/-- Physical serialization of every formula, including unbounded integer
fields, onto the exact binary tape of the recognition problem. -/
theorem formula_writer : PolynomialWriter treeTape formulaCode := by
  obtain ⟨m,C,d,h⟩ := event_writer
  refine ⟨m,C,d,fun f => ?_⟩
  simpa only [treeTape,syntax_correct] using h (formulaEvents f)

/-- The machine hypothesis can be restricted to producing the preorder tree
tape. Encoding headers, emitting coefficients and positioning the final
output head are performed by the proved single-tape transducer. -/
theorem compilerBound_of_tree_writer (builder : PolynomialWriter voxelsCode
    (fun s => treeTape (Search.sentence s))) : CompilerBound := by
  intro bounds test decideTest
  have serial : PolynomialWriter (fun f : BoundedFormula => treeTape f.val)
      (fun f : BoundedFormula => formulaCode f.val) := by
    obtain ⟨m,C,k,h⟩ := formula_writer
    exact ⟨m,C,k,fun f => h f.val⟩
  have dec := binaryPolytime_precompose (fun f : BoundedFormula => treeTape f.val)
    (fun f : BoundedFormula => formulaCode f.val) id test serial decideTest
  exact binaryPolytime_precompose voxelsCode (fun f : BoundedFormula => treeTape f.val)
    (fun s => ⟨Search.sentence s,bounds s⟩) test builder dec

end IsohedralPolycube.FieldTape
