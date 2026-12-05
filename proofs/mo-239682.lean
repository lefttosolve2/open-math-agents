import OMAStatements.S_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hpos : 0 < ‖r - 1‖ := norm_pos_iff.mpr hne
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ j ∈ Finset.range n, r ^ (s + j)) * (r - 1) = r ^ s * (r ^ n - 1) := by
    have h1 : (∑ j ∈ Finset.range n, r ^ (s + j)) = r ^ s * ∑ j ∈ Finset.range n, r ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => pow_add r s j)
    rw [h1, mul_assoc, geom_sum_mul]
  have hnorm : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum, norm_mul, norm_pow, hr, one_pow, one_mul]
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [norm_pow, hr, one_pow, norm_one]
        norm_num
  have hS : 0 ≤ ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ := norm_nonneg _
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hnpos (mul_pos hnpos hpos)]
  have h3 := mul_le_mul_of_nonneg_left hnorm hnpos.le
  linarith
