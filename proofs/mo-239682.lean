import OMAStatements.S_mo_239682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hpos : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr1)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ j ∈ Finset.range n, r ^ (s+j) = r ^ s * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => pow_add r s j)
  have h1 : ‖r ^ n‖ = 1 := by rw [norm_pow, hr, one_pow]
  have hgeo : ‖∑ j ∈ Finset.range n, r ^ j‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    have h2 := norm_sub_le (r ^ n) (1 : ℂ)
    rw [h1, norm_one] at h2
    linarith
  rw [hsum, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast]
  rw [div_le_div_iff₀ hn' (mul_pos hn' hpos)]
  have h3 := mul_le_mul_of_nonneg_left hgeo hn'.le
  nlinarith [h3, norm_nonneg (∑ j ∈ Finset.range n, r ^ j)]
