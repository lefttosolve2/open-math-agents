import OMAStatements.S_mo_86151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  constructor
  · intro B _ M mem
    rw [iSup_eq_bot]
    intro r
    rw [eq_bot_iff]
    refine (iInf_le _ r).trans ?_
    simp [himp_eq]
  · refine ⟨Unit, fun _ _ => 1 / 2, fun _ _ => by norm_num, ?_⟩
    simp
    norm_num
