module

public import IsohedralPolycube.NativeParser
public import IsohedralPolycube.NativePass
public import IsohedralPolycube.GroundFormula

@[expose] public section
noncomputable section
namespace IsohedralPolycube.BoundedMachine
open Search Search.Projection Search.Projection.RootTemplates NativeSyntax SymbolSweep

def normal (f : BoundedFormula) : QuantifierFreeFormula :=
  ⟨eliminateBounded 597 3 f.val,
    (eliminateBounded_correct 597 3 f.val f.property.2.1 f.property.2.2).1⟩

attribute [local irreducible] eliminateBounded

theorem reduction :
    PolynomialWriter (fun f : BoundedFormula => formulaCode f.val)
      (fun f => encode (form (normal f).val)) := by
  let boundedScope (f : BoundedFormula) : NativePass.Scoped := ⟨f.val, f.property.1⟩
  change PolynomialWriter (fun f : BoundedFormula => formulaCode f.val)
    (fun f => encode (form (eliminateBounded 597 3 f.val)))
  exact (NativeParser.formula_writer.pull (fun f : BoundedFormula => f.val)).comp
    ((NativePass.eliminate_writer 597 3).pull boundedScope)

private theorem read_bool : BinaryPolytime (fun b : Bool => [b]) (fun b => b=true) := by
  let reader : Machine := ⟨0,fun _ c => .halt (c.getD false)⟩
  exact ⟨reader,1,0,fun b => ⟨b,by simp [answer,reader,Machine.run],Iff.rfl⟩⟩

theorem decision_of_evaluator
    (eval : PolynomialWriter (fun f : QuantifierFreeFormula => encode (form f.val))
      (fun f => [Parametric.rationalTest f.val])) : BoundedRealDecision := by
  let bit (f : BoundedFormula) := Parametric.rationalTest (normal f).val
  have printer := reduction.comp (eval.pull normal)
  obtain ⟨m,C,k,run⟩ := binaryPolytime_precompose (fun f : BoundedFormula => formulaCode f.val)
    (fun b : Bool => [b]) bit (fun b => b=true) printer read_bool
  refine ⟨m,C,k,fun f => ?_⟩
  obtain ⟨b,time,spec⟩ := run f
  have sem : (normal f).val.TrueAt (fun _ => 0) ↔ f.val.TrueAt (fun _ => 0) := by
    change (eliminateBounded 597 3 f.val).TrueAt (fun _ => 0) ↔ _
    exact (eliminateBounded_correct 597 3 f.val f.property.2.1 f.property.2.2).2 _
  have evaluate := Parametric.rationalTest_correct (normal f).val (normal f).property
  exact ⟨b, time, spec.trans (evaluate.trans sem)⟩

end IsohedralPolycube.BoundedMachine
