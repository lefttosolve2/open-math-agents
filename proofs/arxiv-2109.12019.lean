import OMAStatements.S_arxiv_2109_12019
import Mathlib

/-!
Write `h x c = x log (x / c) - x + c`. For `x ≥ 0`, `c > 0`: `h x c ≥ 0` (from
`log (c / x) ≤ c / x - 1`) and `x ≤ 2 (h x c + c)` (from `log (2 c / x) ≤ 2 c / x - 1` and
`log 2 ≥ 1 / 2`). The first claim holds because `u i ≥ 0` almost everywhere. For the second,
integrate the pointwise bound against the probability measure and bound the `i`-th terms by the
sums over all indices, whose terms are nonnegative.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hmeas hnn hpos hint i
  have hh0 : ∀ x c : ℝ, 0 ≤ x → 0 < c → 0 ≤ OMA.S_arxiv_2109_12019.entropyDensity x c := by
    intro x c hx hc
    unfold OMA.S_arxiv_2109_12019.entropyDensity
    rcases eq_or_lt_of_le hx with h0 | hx0
    · rw [← h0, zero_mul, sub_zero, zero_add]
      exact hc.le
    · have h1 : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos (div_pos hc hx0)
      have h2 : Real.log (x / c) = -Real.log (c / x) := by
        rw [← Real.log_inv, inv_div]
      have h3 : x * (c / x - 1) = c - x := by
        rw [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one]
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hkey : ∀ x c : ℝ, 0 ≤ x → 0 < c →
      x ≤ 2 * (OMA.S_arxiv_2109_12019.entropyDensity x c + c) := by
    intro x c hx hc
    unfold OMA.S_arxiv_2109_12019.entropyDensity
    rcases eq_or_lt_of_le hx with h0 | hx0
    · rw [← h0, zero_mul, sub_zero, zero_add]
      linarith
    · have h1 : Real.log (2 * c / x) ≤ 2 * c / x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have e : x / c = 2 / (2 * c / x) := by
        rw [div_div_eq_mul_div, mul_div_mul_left _ _ two_ne_zero]
      have h2 : Real.log (x / c) = Real.log 2 - Real.log (2 * c / x) := by
        rw [e, Real.log_div two_ne_zero (by positivity)]
      have h3 : x * (2 * c / x - 1) = 2 * c - x := by
        rw [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one]
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h4 := Real.log_two_gt_d9
        linarith
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hx0.le, mul_le_mul_of_nonneg_left hlog2 hx0.le]
  have hae : ∀ j, ∀ᵐ x ∂μ, 0 ≤ OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) := by
    intro j
    filter_upwards [hnn j] with x hx
    exact hh0 _ _ hx (hpos j)
  constructor
  · refine integral_congr_ae ?_
    filter_upwards [hnn i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  · have hA : ∫ x, u i x ∂μ
        ≤ ∫ x, 2 * (OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + uInf i) ∂μ := by
      refine integral_mono_of_nonneg (hnn i)
        (((hint i).add (integrable_const (uInf i))).const_mul 2) ?_
      filter_upwards [hnn i] with x hx
      exact hkey _ _ hx (hpos i)
    have hB : ∫ x, 2 * (OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + uInf i) ∂μ
        = 2 * ((∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) ∂μ) + uInf i) := by
      rw [integral_const_mul, integral_add (hint i) (integrable_const _), integral_const]
      simp
    have hC : ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) ∂μ
        ≤ ∑ j, ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ :=
      Finset.single_le_sum
        (f := fun j => ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ)
        (fun j _ => integral_nonneg_of_ae (hae j)) (Finset.mem_univ i)
    have hD : uInf i ≤ ∑ j, uInf j :=
      Finset.single_le_sum (f := uInf) (fun j _ => (hpos j).le) (Finset.mem_univ i)
    rw [hB] at hA
    linarith
