import OMAStatements.S_mo_363030
import Mathlib

/-!
Triangle inequality: the sign factor has absolute value one, the normalising factor is a
nonnegative square root product, and each term of the sum is bounded in absolute value by its
nonnegative coefficient since `0 ≤ x ≤ 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _ hx0 hx1
  show |(if m < 0 then (1:ℝ) else (-1:ℝ)^m.natAbs) *
      (OMA.S_mo_363030.normFactor n m.natAbs * Real.sqrt ((1-x^2)^m.natAbs)) *
      ∑ j ∈ Finset.range ((n-m.natAbs)/2+1),
        (-1:ℝ)^j * OMA.S_mo_363030.c n m.natAbs j * x^(n-m.natAbs-2*j)| ≤ _
  have hs : |(if m < 0 then (1:ℝ) else (-1:ℝ)^m.natAbs)| = 1 := by
    split_ifs <;> simp
  have hN : 0 ≤ OMA.S_mo_363030.normFactor n m.natAbs * Real.sqrt ((1-x^2)^m.natAbs) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hN]
  refine mul_le_mul_of_nonneg_left ?_ hN
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hc : 0 ≤ OMA.S_mo_363030.c n m.natAbs j := by
    unfold OMA.S_mo_363030.c
    positivity
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc,
    abs_of_nonneg (pow_nonneg hx0 _)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ hx0 hx1)
