import OMAStatements.S_mse_2765353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2765353.main := by
  have key : ∀ n : ℕ, (1 : ℝ) ≤ 4 ^ n * ((n.factorial : ℝ)) ^ 2 / ((2 * n).factorial : ℝ) := by
    intro n
    have hf : (2 * n).factorial = (2 * n).choose n * n.factorial * n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at this
      exact this.symm
    have hc : (2 * n).choose n ≤ 4 ^ n := by
      calc (2 * n).choose n ≤ 2 ^ (2 * n) := by
            first
            | exact Nat.choose_le_two_pow _ _
            | (rw [← Nat.sum_range_choose]
               exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    have hpos : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [le_div_iff₀ hpos, one_mul, hf]
    push_cast
    have hc' : (((2 * n).choose n : ℕ) : ℝ) ≤ 4 ^ n := by exact_mod_cast hc
    have hff : (0 : ℝ) ≤ ((n.factorial : ℝ)) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc' hff]
  intro h
  have ht := h.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 one_pos
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := key N
  have h3 := le_abs_self (4 ^ N * ((N.factorial : ℝ)) ^ 2 / ((2 * N).factorial : ℝ))
  linarith
