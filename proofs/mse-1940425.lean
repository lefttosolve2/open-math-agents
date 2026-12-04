import OMAStatements.S_mse_1940425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1940425.main := by
  have helper : ∀ n : ℕ, 1 ≤ n → (∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))) ^ 2 * (2 * (n : ℝ) + 1) < 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.prod_singleton]
      norm_num
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega), mul_pow]
      push_cast
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have key : ((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1))) ^ 2 * (2 * ((m : ℝ) + 1) + 1) ≤ 2 * (m : ℝ) + 1 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (∏ k ∈ Finset.Icc 1 m, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))))]
  intro n hn
  have h := helper n hn
  have hP : 0 < ∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) := by
    apply Finset.prod_pos
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    apply div_pos <;> linarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) + 1 by positivity)
  have hs0 : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [lt_div_iff₀ hs0]
  have e : ((∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))) * √(2 * (n : ℝ) + 1)) ^ 2
      = (∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))) ^ 2 * (2 * (n : ℝ) + 1) := by
    rw [mul_pow, hs]
  nlinarith [e, h, mul_pos hP hs0]
