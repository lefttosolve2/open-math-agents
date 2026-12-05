import OMAStatements.S_mse_2260778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2260778.main := by
  have key : ∀ n : ℕ, 1 ≤ n → 0 ≤ ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) / (2 * k) ∧
      (∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) / (2 * k)) ^ 2 ≤ 1 / (3 * (n : ℝ) + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.Icc_self]
    | succ n hn ih =>
      obtain ⟨h0, h1⟩ := ih
      rw [Finset.prod_Icc_succ_top (by omega)]
      push_cast
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hr : 0 ≤ (2 * ((n : ℝ) + 1) - 1) / (2 * ((n : ℝ) + 1)) := by apply div_nonneg <;> linarith
      refine ⟨mul_nonneg h0 hr, ?_⟩
      rw [mul_pow, div_pow]
      have step : (2 * ((n : ℝ) + 1) - 1) ^ 2 / (2 * ((n : ℝ) + 1)) ^ 2 * (1 / (3 * (n : ℝ) + 1)) ≤
          1 / (3 * ((n : ℝ) + 1) + 1) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc _ ≤ 1 / (3 * (n : ℝ) + 1) * ((2 * ((n : ℝ) + 1) - 1) ^ 2 / (2 * ((n : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * ((n : ℝ) + 1) - 1) ^ 2 / (2 * ((n : ℝ) + 1)) ^ 2 * (1 / (3 * (n : ℝ) + 1)) := mul_comm _ _
        _ ≤ _ := step
  intro n hn
  obtain ⟨h0, h1⟩ := key n hn
  set P := ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) / (2 * k) with hP
  have h3 : (0 : ℝ) < 3 * n + 1 := by positivity
  have hs : 0 < Real.sqrt (3 * (n : ℝ) + 1) := Real.sqrt_pos.mpr h3
  have h1' : P ^ 2 * (3 * n + 1) ≤ 1 := by rwa [le_div_iff₀ h3] at h1
  have hw : (P * Real.sqrt (3 * (n : ℝ) + 1)) ^ 2 = P ^ 2 * (3 * n + 1) := by
    rw [mul_pow, Real.sq_sqrt h3.le]
  rw [le_div_iff₀ hs]
  nlinarith [hw, h1', mul_nonneg h0 hs.le]
