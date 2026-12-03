import OMAStatements.S_mo_272830

open OMA.S_mo_272830
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro n M _ _ _ _ _ _
  let e : SmoothFun n M ≃ PositiveFun n M := {
    toFun f := ⟨fun x => Real.exp (f.val x),
      Real.contDiff_exp.contMDiff.comp f.property, fun _ => Real.exp_pos _⟩
    invFun f := ⟨fun x => Real.log (f.val x), by
      intro x
      exact ((Real.contDiffAt_log.mpr (f.property.2 x).ne').contMDiffAt).comp x (f.property.1 x)⟩
    left_inv f := by
      apply Subtype.ext
      funext x
      exact Real.log_exp _
    right_inv f := by
      apply Subtype.ext
      funext x
      exact Real.exp_log (f.property.2 x) }
  refine ⟨e, fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    exact Real.contDiff_exp.contMDiff.comp hc
  · intro c hc
    intro p
    exact ((Real.contDiffAt_log.mpr ((c p.1).property.2 p.2).ne').contMDiffAt).comp p (hc p)
