import OMAStatements.S_mo_284765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have h1 : ‖a ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have h2 : ‖b ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg b) hb n
  have h3 := norm_add_le (a ^ n) (b ^ n)
  linarith
