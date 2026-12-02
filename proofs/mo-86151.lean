import OMAStatements.S_mo_86151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  constructor
  · intro B _ M mem
    apply bot_unique
    refine iSup_le fun r ↦ (iInf_le _ r).trans ?_
    simp [himp_eq]
  · refine ⟨Unit, fun _ _ ↦ (1/2 : ℝ), by norm_num, ?_⟩
    norm_num
