import OMAStatements.S_mo_284765
import Mathlib

-- Triangle inequality, multiplicativity of the norm, and monotonicity of powers.

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have h1 : ‖a ^ n‖ ≤ R ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have h2 : ‖b ^ n‖ ≤ R ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg b) hb n
  calc ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ ≤ R ^ n + R ^ n := add_le_add h1 h2
    _ = 2 * R ^ n := by ring
