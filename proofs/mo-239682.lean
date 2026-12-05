import OMAStatements.S_mo_239682
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hsum : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    rw [← geom_sum_eq hr1, Finset.mul_sum]; simp [pow_add]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr1)
  have hnum : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hr]; norm_num
  rw [hsum, norm_div, norm_mul, norm_div, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast,
    div_div, mul_comm ‖r - 1‖]
  exact div_le_div_of_nonneg_right hnum (by positivity)
