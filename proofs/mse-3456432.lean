import OMAStatements.S_mse_3456432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3456432.main := by
  intro x h0 hs
  have hb : ∀ n : ℕ, 5 / 4 ≤ x (n + 1) ∧ x (n + 1) ≤ 2 := by
    intro n
    induction n with
    | zero =>
      rw [hs 0, h0]
      norm_num
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      have hv : 0 < x (m + 1) := by linarith
      have hw : x (m + 1) * (1 / x (m + 1)) = 1 := mul_one_div_cancel hv.ne.symm
      have hw0 : 0 < 1 / x (m + 1) := one_div_pos.mpr hv
      rw [hs (m + 1), div_eq_mul_one_div (x (m + 1) + 3) (x (m + 1))]
      constructor <;> nlinarith
  have hc : ∀ n : ℕ, |x (n + 1 + 1) - 3 / 2| ≤ 4 / 5 * |x (n + 1) - 3 / 2| := by
    intro n
    obtain ⟨h1, h2⟩ := hb n
    have hv : 0 < x (n + 1) := by linarith
    have hw : x (n + 1) * (1 / x (n + 1)) = 1 := mul_one_div_cancel hv.ne.symm
    have hw0 : 0 < 1 / x (n + 1) := one_div_pos.mpr hv
    have hw1 : 1 / x (n + 1) ≤ 4 / 5 := by nlinarith
    have e : x (n + 1 + 1) - 3 / 2 = -(x (n + 1) - 3 / 2) * (1 / x (n + 1)) := by
      rw [hs (n + 1), div_eq_mul_one_div (x (n + 1) + 3) (x (n + 1))]
      linear_combination (3 / 2 : ℝ) * hw
    rw [e, abs_mul, abs_neg, abs_of_pos hw0]
    nlinarith [abs_nonneg (x (n + 1) - 3 / 2)]
  have hd : ∀ n : ℕ, |x (n + 1) - 3 / 2| ≤ 1 / 2 * (4 / 5 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hs 0, h0]
      norm_num
    | succ m ih =>
      calc |x (m + 1 + 1) - 3 / 2| ≤ 4 / 5 * |x (m + 1) - 3 / 2| := hc m
        _ ≤ 4 / 5 * (1 / 2 * (4 / 5 : ℝ) ^ m) := by linarith
        _ = 1 / 2 * (4 / 5 : ℝ) ^ (m + 1) := by ring
  rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Filter.Tendsto (fun n : ℕ => 1 / 2 * (4 / 5 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (1 / 2)
    rw [mul_zero] at this
    exact this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hd n) hg
