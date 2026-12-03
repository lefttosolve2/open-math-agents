import OMAStatements.S_mo_327931
import Mathlib
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_327931.main := by
  constructor
  · intro J _ _
    infer_instance
  · intro h
    have hh : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := h.eq_of_src _ _
    have h10 : (1 : ℚ) = 0 := by
      simpa using congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f (1 : ℚ)) hh
    exact one_ne_zero h10
