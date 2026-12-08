import OMAStatements.S_mse_112579
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_112579.main := by
  intro a ha
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hg : Summable (fun n : ℕ => (a n ^ 2 + 1 / (n : ℝ) ^ 2) / 2) := (ha.add hs).div_const 2
  have hb : ∀ n : ℕ, ‖a n / n‖ ≤ (a n ^ 2 + 1 / (n : ℝ) ^ 2) / 2 := by
    intro n
    obtain rfl | hpos := Nat.eq_zero_or_pos n
    · first
      | (simp; positivity)
      | simp
      | positivity
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hu : 1 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 1 := by
        field_simp
      have hb2 : a n ^ 2 * (n : ℝ) ^ 2 = (|a n| * n) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      rw [div_le_iff₀ hn]
      have key : |a n| * n ≤ (a n ^ 2 + 1 / (n : ℝ) ^ 2) / 2 * n * n := by
        nlinarith [sq_nonneg (|a n| * n - 1), hu, hb2]
      exact le_of_mul_le_mul_right key hn
  first
  | exact Summable.of_norm_bounded hg hb
  | exact Summable.of_norm_bounded _ hg hb
