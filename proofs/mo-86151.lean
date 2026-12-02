import OMAStatements.S_mo_86151
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  constructor
  · intro B _ M mem
    rw [← le_bot_iff]
    refine iSup_le fun r => ?_
    refine (iInf_le (fun x => (mem x r ⇨ (mem x x)ᶜ) ⊓ ((mem x x)ᶜ ⇨ mem x r)) r).trans ?_
    rw [himp_eq, himp_eq, compl_compl, sup_idem, sup_idem, compl_inf_eq_bot]
  · refine ⟨Unit, fun _ _ => 1 / 2, fun _ _ => by norm_num, ?_⟩
    rw [ciSup_unique, ciInf_unique]
    norm_num
