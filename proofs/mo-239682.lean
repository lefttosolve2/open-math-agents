import OMAStatements.S_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hsum : (∑ j ∈ Finset.range n, r ^ (s + j)) * (r - 1) = r ^ s * (r ^ n - 1) := by
    have h1 : ∀ j, r ^ (s + j) = r ^ s * r ^ j := fun j => pow_add r s j
    simp_rw [h1]
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr1_pos : 0 < ‖r - 1‖ := norm_pos_iff.mpr hr1_ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnum : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum, norm_mul, norm_pow, hr, one_pow, one_mul]
    calc
      ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖r‖ ^ n + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hr, one_pow]; norm_num
  have h1 : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ ≤ 2 / ‖r - 1‖ :=
    (le_div_iff₀ hr1_pos).mpr hnum
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ / (n : ℝ) ≤ (2 / ‖r - 1‖) / (n : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    _ = 2 / ((n : ℝ) * ‖r - 1‖) := by rw [div_div, mul_comm]
