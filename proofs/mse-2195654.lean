import OMAStatements.S_mse_2195654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2195654.main := by
  intro x h1 hr
  have inv : ∀ n, 1 ≤ n → 0 < x n ∧ x n ≤ 3 ∧ x n ^ 2 - 4 * x n + 1 < 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1]
      norm_num
    | succ n hn ih =>
      obtain ⟨a, b, c⟩ := ih
      have hd : 0 < 4 - x n := by linarith
      have hy : (4 - x n) * (1 / (4 - x n)) = 1 := mul_one_div_cancel hd.ne'
      have hu : 0 < 1 / (4 - x n) := div_pos one_pos hd
      rw [hr n hn]
      refine ⟨hu, ?_, ?_⟩
      · rw [div_le_iff₀ hd]
        linarith
      · have e : (1 / (4 - x n)) ^ 2 - 4 * (1 / (4 - x n)) + 1
            = (1 / (4 - x n)) ^ 2 * (x n ^ 2 - 4 * x n + 1) := by
          linear_combination (1 / (4 - x n) * x n - 1) * hy
        rw [e]
        exact mul_neg_of_pos_of_neg (pow_pos hu 2) c
  intro n hn
  obtain ⟨a, b, c⟩ := inv n hn
  have hd : 0 < 4 - x n := by linarith
  rw [hr n hn]
  refine ⟨div_pos one_pos hd, ?_, by linarith⟩
  rw [div_lt_iff₀ hd]
  nlinarith
