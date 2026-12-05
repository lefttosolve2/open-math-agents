import OMAStatements.S_mo_239682

-- Problem: mo-239682
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hne : r - 1 ≠ 0 := sub_ne_zero.2 hr1
  have hsum : (∑ j ∈ Finset.range n, r ^ (s + j)) * (r - 1) = r ^ s * (r ^ n - 1) := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hpos : 0 < ‖r - 1‖ := norm_pos_iff.2 hne
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum, norm_mul, norm_pow, hr, one_pow, one_mul]
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [norm_pow, hr, one_pow, norm_one]
        norm_num
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hn' (mul_pos hn' hpos)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hn'.le]
