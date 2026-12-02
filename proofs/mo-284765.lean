import OMAStatements.S_mo_284765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have hR : 0 ≤ R := le_trans (norm_nonneg a) ha
  have h1 : ‖a ^ n‖ ≤ R ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have h2 : ‖b ^ n‖ ≤ R ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg b) hb n
  calc ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ ≤ 2 * R ^ n := by linarith
