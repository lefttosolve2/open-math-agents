import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  intro α β
  have e1 : α * (1 + 2 * p) ^ 3 = p * (2 + p) ^ 3 := by
    exact div_mul_cancel₀ _ (pow_ne_zero 3 hp)
  have e2 : β * (1 + 2 * p) = p ^ 3 * (2 + p) := by
    exact div_mul_cancel₀ _ hp
  have hd : (1 + 2 * p) ^ 12 ≠ 0 := pow_ne_zero _ hp
  apply mul_left_cancel₀ hd
  rw [mul_zero]
  have k : ∀ a b d : ℝ, d ^ 12 * ((a ^ 2 + b ^ 2 + 6 * a * b) ^ 2 - 16 * a * b * (4 * (1 + a * b) - 3 * (a + b)) ^ 2)
     = ((a * d ^ 3) ^ 2 + (b * d) ^ 2 * d ^ 4 + 6 * (a * d ^ 3) * (b * d) * d ^ 2) ^ 2
       - 16 * (a * d ^ 3) * (b * d) * (4 * (d ^ 4 + (a * d ^ 3) * (b * d)) - 3 * ((a * d ^ 3) * d + (b * d) * d ^ 3)) ^ 2 := by
    intro a b d; ring
  rw [k, e1, e2]
  ring
