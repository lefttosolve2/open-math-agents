import OMAStatements.S_mse_4683123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4683123.main := by
  have hb : ∀ n : ℕ, 0 ≤ (1 + Real.cos n) / (2 + Real.cos n) ∧ (1 + Real.cos n) / (2 + Real.cos n) ≤ 2 / 3 := by
    intro n
    have h1 := Real.neg_one_le_cos (n : ℝ)
    have h2 := Real.cos_le_one (n : ℝ)
    have hp : 0 < 2 + Real.cos n := by linarith
    constructor
    · exact div_nonneg (by linarith) hp.le
    · rw [div_le_iff₀ hp]
      linarith
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg (hb n).1 _) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num))
  obtain ⟨h0, h1⟩ := hb n
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) n
