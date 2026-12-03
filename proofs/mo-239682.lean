import OMAStatements.S_mo_239682

namespace OMA.P_mo_239682
open OMA.S_mo_239682

theorem solution : ∀ (r : ℂ) (s n : ℕ), ‖r‖ = 1 → r ≠ 1 → 0 < n →
    ‖(∑ j ∈ Finset.range n, r ^ (s+j)) / (n : ℂ)‖ ≤
      2 / ((n : ℝ) * ‖r - 1‖) := by
  intro r s n hr hr1 hn
  have hgeom : (∑ j ∈ Finset.range n, r ^ (s + j)) * (r - 1) = r ^ s * (r ^ n - 1) := by
    have h1 : (∑ j ∈ Finset.range n, r ^ (s + j)) = r ^ s * ∑ j ∈ Finset.range n, r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
    rw [h1, mul_assoc, geom_sum_mul r n]
  have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hsum_eq : (∑ j ∈ Finset.range n, r ^ (s + j)) = r ^ s * (r ^ n - 1) / (r - 1) := by
    rw [eq_div_iff hr1_ne]
    exact hgeom
  rw [hsum_eq, norm_div, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul,
      Complex.norm_natCast]
  have hnum : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hr, one_pow, norm_one]
      _ = 2 := by norm_num
  rw [div_div, mul_comm ‖r - 1‖ (n : ℝ)]
  exact div_le_div_of_nonneg_right hnum (by positivity)

end OMA.P_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := OMA.P_mo_239682.solution
