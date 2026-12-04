import OMAStatements.S_mo_450773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := fun h => hx (by simpa using congrArg b.symm h)
    exact (a.bijective.comp (hL (b x) hbx)).comp c.bijective
  · have hcy : c y ≠ 0 := fun h => hy (by simpa using congrArg c.symm h)
    exact (a.bijective.comp (hR (c y) hcy)).comp b.bijective
