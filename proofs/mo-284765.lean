import OMAStatements.S_mo_284765
import Mathlib

-- Credit: @Oceanswave

/-!
Triangle inequality and multiplicativity of the complex norm yield
`‖a ^ n + b ^ n‖ ≤ ‖a‖ ^ n + ‖b‖ ^ n ≤ R ^ n + R ^ n = 2 * R ^ n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have h1 : ‖a ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have h2 : ‖b ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg b) hb n
  calc
    ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le (a ^ n) (b ^ n)
    _ ≤ R ^ n + R ^ n := add_le_add h1 h2
    _ = 2 * R ^ n := by ring
