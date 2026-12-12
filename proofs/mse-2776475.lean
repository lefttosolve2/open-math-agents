import OMAStatements.S_mse_2776475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2776475.main := by
  intro k a x hk ha h0 hs
  have hk0 : k ≠ 0 := by omega
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * a + 1 → 0 ≤ t ^ (1 / (k : ℝ)) ∧ t ^ (1 / (k : ℝ)) ≤ a + 1 := by
    intro t ht0 ht
    refine ⟨Real.rpow_nonneg ht0 _, ?_⟩
    have h1 : (1 : ℝ) ≤ a + 1 := by linarith
    have h2 : (a + 1) ^ 2 ≤ (a + 1) ^ k := pow_le_pow_right₀ h1 hk
    have h3 : t ≤ (a + 1) ^ k := by nlinarith [sq_nonneg a]
    calc t ^ (1 / (k : ℝ)) ≤ ((a + 1) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow ht0 h3 (by positivity)
      _ = a + 1 := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast (by linarith) hk0
  have hall : ∀ n, 0 ≤ x n ∧ x n ≤ a + 1 := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact key a ha.le (by linarith)
    | succ m ih =>
      rw [hs m]
      exact key (a + x m) (by linarith [ih.1]) (by linarith [ih.2])
  exact ⟨a + 1, fun n => (hall n).2⟩
