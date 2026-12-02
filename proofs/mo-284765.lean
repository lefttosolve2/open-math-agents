import OMAStatements.S_mo_284765
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have h1 : ‖a^n‖ ≤ R^n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha n
  have h2 : ‖b^n‖ ≤ R^n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb n
  linarith [norm_add_le (a^n) (b^n)]
