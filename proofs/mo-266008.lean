import OMAStatements.S_mo_266008
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y h hY
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hY
  · have hp' := h p hp
    have : 0 < (p : ℝ) := by exact_mod_cast hp'.1.pos
    have : f p / p ≤ f p := div_le_self hp'.2.1 (by exact_mod_cast hp'.1.one_lt.le)
    have : f p / p ≤ 1 := by linarith [hp'.2.2]
    have : 0 < 1 - f p / p := by
      have : f p / p < 1 := lt_of_le_of_lt (div_le_self hp'.2.1 (by exact_mod_cast hp'.1.one_lt.le)) hp'.2.2
      linarith
    positivity
  · have hp' := h p hp
    have h1 : f p / p ≤ f p := div_le_self hp'.2.1 (by exact_mod_cast hp'.1.one_lt.le)
    have h2 : 0 < 1 - f p := by linarith [hp'.2.2]
    exact inv_anti₀ h2 (by linarith)
