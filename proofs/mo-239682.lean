import OMAStatements.S_mo_239682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hnorm : 0 < ‖r - 1‖ := norm_pos_iff.mpr hsub
  have e : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    rw [← geom_sum_eq hr1, Finset.mul_sum]
    simp [pow_add]
  rw [e, norm_div, norm_mul, norm_div, norm_pow, hr, one_pow, one_mul]
  have h2 : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hr, one_pow, norm_one]; norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.norm_natCast, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 ≤ (n : ℝ) * ‖r - 1‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 hpos]
