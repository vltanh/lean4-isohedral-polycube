module
public import IsohedralPolycube.GridValues
public import IsohedralPolycube.SourceValues
public import IsohedralPolycube.SyntaxAgreement
@[expose] public section
namespace IsohedralPolycube.MemberAgreement
open PhysicalSource PhysicalTerms PhysicalSentence TemplateSyntax PositionValues SourceValues GridValues SyntaxAgreement Search

def VecAt {A} (x : PhysicalSentence.V A) (w : List A) (y : Vec) := ∀ j, T ((x j).tree w) (y j)
def MatAt {A} (x : PhysicalSentence.M A) (w : List A) (y : Mat) := ∀ i j, T ((x i j).tree w) (y i j)

theorem vec_ok {A} (x : Vec) (w : List A) : VecAt (vec x) w x := fun _ => .refl _
theorem mat_ok {A} (x : Mat) (w : List A) : MatAt (matrix x) w x := fun _ _ => .refl _
theorem act_ok {A} {w : List A} {m m' x x'} (h : MatAt m w m') (k : VecAt x w x') :
    VecAt (actP m x) w (act m' x') := fun i =>
  ((h i 0).mul (k 0)).add (((h i 1).mul (k 1)).add ((h i 2).mul (k 2)))
theorem diff_ok {A} {w : List A} {x x' y y'} (h : VecAt x w x') (k : VecAt y w y') :
    VecAt (diff x y) w (subV x' y') := fun j => (h j).sub (k j)
theorem undo_ok {A} {w : List A} {x x'} (i : ℕ) (h : VecAt x w x') :
    VecAt (undo i x) w (unplace i x') := act_ok (mat_ok _ _) (diff_ok h (vec_ok _ _))
theorem eqVec_ok {A} {w : List A} {x x' y y'} (h : VecAt x w x') (k : VecAt y w y') :
    F ((eqVec x y).tree w) (eqV x' y') := by
  rw [eqVec,allFixed_tree]
  exact F.all _ fun j _ => (h j).eq (k j)

theorem shifts_ok {A} (r : A → Cell) (w : List (Triple A)) :
    VecAt (shiftsP r) w (integerV (gridValue r w)) := by
  intro j
  have b := displacement_closed (r ∘ forget) (axisSelect j) w
  exact ⟨fun v => by simpa [shiftsP,gridValue,tripleLabel,label,integerV,Term.val] using
    displacement_value (r ∘ forget) (axisSelect j) w v,b.1,b.2⟩

theorem scaled_centroid (s : List Z3) (j : Axis) (hn : 0<(s.length : ℝ)) :
    (s.length : ℝ)*(centroidCoordinate s j : ℝ)=(s.map fun z => (z j : ℝ)).sum := by
  have add (xs : List Z3) : (((xs.map fun z => (z j : ℚ)).sum : ℚ) : ℝ) =
      (xs.map fun z => (z j : ℝ)).sum := by
    induction xs with
    | nil => norm_num
    | cons a r ih => simp [ih]
  simp only [centroidCoordinate,Rat.cast_div,Rat.cast_natCast,add]
  field_simp

theorem member_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    (o : Bool) {x : PhysicalSentence.V A} {y : Vec} (pt : VecAt x w y) :
    F ((PhysicalSentence.member r o x).tree w) (Search.member s o y) := by
  let rs := positions (picked (row ∘ r)) w
  let rr := r ∘ (Prod.fst : A×Bool → A)
  let z := voxelValue rr Prod.snd
  have data : rs.map z=s := row_values r good
  unfold PhysicalSentence.member Search.member
  change F (anyF rs _) (anyF s _)
  apply F.any_list data
  intro u hu
  rw [allFixed_tree]
  apply F.all
  intro j _
  have ub := selected_base (row ∘ r) w hu
  have ug : u.map rr=cells s := by
    simpa [rr,List.map_map] using (congrArg (List.map r) ub).trans good
  have sn : 0<(s.length : ℝ) := by
    have mem : z u ∈ s := by
      rw [← data]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    have : s≠[] := fun eq => by simp [eq] at mem
    exact_mod_cast List.length_pos_iff.mpr this
  let n := (count rr).tree u
  let c := (sumCoordinates rr j).tree u
  let a := (coordinate rr Prod.snd j).tree u
  let xx := ((x j).pull Prod.fst).tree u
  have nv (v) : n.val v=(s.length : ℝ) := voxel_count rr ug v
  have cv (v) : c.val v=(s.map fun z => (z j : ℝ)).sum := centroid_sum rr ug j v
  have av (v) : a.val v=(z u j : ℝ) := coordinate_value rr Prod.snd u j v
  have xv : T xx (y j) := by simpa only [xx,TermP.pull,ub] using pt j
  have nb : n.maxVar=0 ∧ n.degree=0 := tally_closed _ _
  have cb : c.maxVar=0 ∧ c.degree=0 := centroid_closed rr u j
  have ab : a.maxVar=0 ∧ a.degree=0 := FieldValues.coordinate_closed rr Prod.snd j u
  have bound (k : ℚ) : Scaled (s.length : ℝ) (.mul n (.const k)) (.const k) :=
    ⟨fun v => by
      change n.val v * (k : ℝ) = (s.length : ℝ) * (k : ℝ)
      rw [nv],
      by simp [Term.maxVar, nb], by simp [Term.degree, nb]⟩
  have scaled : Scaled (s.length : ℝ) (.add (.mul n xx) (sub c (.mul n a)))
      (.add (y j) (.const (centroidCoordinate s j-(z u j:ℚ)))) := by
    refine ⟨fun v => ?_,?_,?_⟩
    · simp only [Term.val,sub,nv,cv,av,xv.value,Rat.cast_sub,Rat.cast_intCast,Rat.cast_neg,Rat.cast_one]
      rw [← scaled_centroid s j sn]
      ring
    · simp [Term.maxVar,sub,nb,cb,ab,xv.vars]
    · simp [Term.degree,sub,nb,cb,ab,xv.degree]
  cases o with
  | false => exact ((bound _).le sn scaled).and (scaled.le sn (bound _))
  | true => exact (scaled.le sn (bound _)).neg.and (((bound _).le sn scaled).neg)

theorem tile_ok {A} (r : A → Cell) {w : List A} {s : List Z3} (good : w.map r=cells s)
    (i : ℕ) (o : Bool) {z : PhysicalSentence.V A} {k : Z3} (hz : VecAt z w (integerV k))
    {x : PhysicalSentence.V A} {y : Vec} (pt : VecAt x w y) :
    F ((tile r i z o x).tree w) (tileAt s i k o y) :=
  member_ok r good o (undo_ok i (diff_ok pt (act_ok (mat_ok _ _) hz)))

end IsohedralPolycube.MemberAgreement
