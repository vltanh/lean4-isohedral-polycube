module

public import IsohedralPolycube.NativeSyntax
public import IsohedralPolycube.RankProjection

@[expose] public section
namespace IsohedralPolycube.NativeSyntax

open Search

theorem replace_term (i : Fin 597) (j : ℕ) (t : Term) :
    (term t).flatMap (replace i j) = term (Projection.RootTemplates.atInteger i.val j t) := by
  induction t with
  | var k =>
    by_cases e : k=i.val <;>
      simp [term,replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,
        e,index_eq,index_same]
  | const q =>
    simp [term,replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,
      List.flatMap_map, ← List.map_eq_flatMap]
  | add a b ha hb | mul a b ha hb =>
    simp only [term,List.flatMap_cons,List.flatMap_append,ha,hb]
    simp [replace,Projection.RootTemplates.atInteger,Projection.RootTemplates.termPlug,term]

end IsohedralPolycube.NativeSyntax
