import OMAStatements.S_mse_1822788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1822788.main := by
  intro a h1 hrec n hn
  have key : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n ∧ a n < a (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hrec 1 le_rfl, h1]
      have h2 := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 3 * 1 - 1)
      rw [Real.sqrt_one] at h2
      exact ⟨le_rfl, h2⟩
    | succ m hm ih =>
      obtain ⟨h1m, hlt⟩ := ih
      refine ⟨by linarith, ?_⟩
      calc a (m + 1) = Real.sqrt (3 * a m - 1) := hrec m hm
        _ < Real.sqrt (3 * a (m + 1) - 1) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = a (m + 1 + 1) := (hrec (m + 1) (by omega)).symm
  exact (key n hn).2
