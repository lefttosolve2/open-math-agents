import OMAStatements.S_mse_1507754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1507754.main := by
  intro n _
  have main : ∀ m : ℕ, (∏ k ∈ Finset.Icc 1 m, ((2 * (k : ℝ) - 1) / (2 * k))) ^ 2 * (3 * m + 1) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      push_cast
      set P := ∏ k ∈ Finset.Icc 1 m, ((2 * (k : ℝ) - 1) / (2 * k)) with hP
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hr : ((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1))) ^ 2 * (3 * ((m : ℝ) + 1) + 1) ≤ 3 * m + 1 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      calc (P * ((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1)))) ^ 2 * (3 * ((m : ℝ) + 1) + 1) = P ^ 2 * (((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1))) ^ 2 * (3 * ((m : ℝ) + 1) + 1)) := by ring
        _ ≤ P ^ 2 * (3 * m + 1) := mul_le_mul_of_nonneg_left hr (sq_nonneg P)
        _ ≤ 1 := ih
  have hs : 0 < Real.sqrt (3 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 * n + 1 by positivity)
  have hm := main n
  have hP0 : 0 ≤ ∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * k)) := by
    apply Finset.prod_nonneg
    intro k hk
    rw [Finset.mem_Icc] at hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    apply div_nonneg <;> linarith
  generalize (∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * k))) = P at hm hP0 ⊢
  generalize Real.sqrt (3 * (n : ℝ) + 1) = s at hs h3 ⊢
  have key : (P * s) ^ 2 ≤ 1 := by rw [mul_pow, h3]; exact hm
  nlinarith [mul_nonneg hP0 hs.le]
