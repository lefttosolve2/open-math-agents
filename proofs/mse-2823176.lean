import OMAStatements.S_mse_2823176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2823176.main := by
  intro x C hC0 hC1 h
  have hb : ∀ n, dist (x n) (x (n + 1)) ≤ |x 1 - x 0| * C ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, zero_add, Real.dist_eq]
      exact (abs_sub_comm _ _).le
    | succ k ih =>
      rw [Real.dist_eq, abs_sub_comm] at ih ⊢
      calc |x (k + 1 + 1) - x (k + 1)| ≤ C * |x (k + 1) - x k| := h k
        _ ≤ C * (|x 1 - x 0| * C ^ k) := mul_le_mul_of_nonneg_left ih hC0.le
        _ = |x 1 - x 0| * C ^ (k + 1) := by ring
  exact cauchySeq_of_le_geometric C (|x 1 - x 0|) hC1 hb
