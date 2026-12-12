import OMAStatements.S_mo_363030
import Mathlib
-- Credit: @pankajarm
theorem OMA.legendre_bound_aux : ∀ (n : ℕ) (m : ℤ) (x : ℝ), m.natAbs ≤ n → 0 ≤ x → x ≤ 1 →
  |OMA.S_mo_363030.L n m x| ≤ OMA.S_mo_363030.normFactor n m.natAbs * Real.sqrt ((1-x^2)^m.natAbs) *
    ∑ j ∈ Finset.range ((n-m.natAbs)/2+1), OMA.S_mo_363030.c n m.natAbs j := by
  intro n m x _ hx0 hx1
  have hc : ∀ q j, 0 ≤ OMA.S_mo_363030.c n q j := by
    intro q j; unfold OMA.S_mo_363030.c; positivity
  have hnf : 0 ≤ OMA.S_mo_363030.normFactor n m.natAbs := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt ((1-x^2)^m.natAbs) := Real.sqrt_nonneg _
  unfold OMA.S_mo_363030.L
  simp only
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hnf hsq)]
  have hs : |(if m < 0 then 1 else (-1:ℝ)^m.natAbs)| = 1 := by split_ifs <;> simp
  rw [hs, one_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hnf hsq)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hc _ _),
    abs_of_nonneg (pow_nonneg hx0 _)]
  exact mul_le_of_le_one_right (hc _ _) (pow_le_one₀ hx0 hx1)

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := OMA.legendre_bound_aux
