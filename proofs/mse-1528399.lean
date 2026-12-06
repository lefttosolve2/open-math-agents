import OMAStatements.S_mse_1528399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1528399.main := by
  have hb : ∀ k : ℕ, ‖Real.sin ((k : ℝ) + 1) / 2 ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)),
      div_le_iff₀ (by positivity)]
    have h1 := Real.abs_sin_le_one ((k : ℝ) + 1)
    have h2 : (1 / 2 : ℝ) ^ k * 2 ^ (k + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    linarith
  have hs := Summable.of_norm_bounded summable_geometric_two hb
  exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
