import OMAStatements.S_arxiv_2109_12019
import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_arxiv_2109_12019

theorem ent_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ entropyDensity x y := by
  unfold entropyDensity
  rcases hx.lt_or_eq with hx | rfl
  · have := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div] at this
    have h2 : x * (1 - y / x) ≤ x * Real.log (x / y) := mul_le_mul_of_nonneg_left this hx.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at h2
    linarith
  · simp; linarith

theorem pt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x ≤ 2 * entropyDensity x y + 2 * y := by
  unfold entropyDensity
  rcases hx.lt_or_eq with hx | rfl
  · set w := Real.sqrt (x / y) with hw
    have hw0 : 0 < w := Real.sqrt_pos.2 (div_pos hx hy)
    have hww : w * w = x / y := Real.mul_self_sqrt (div_pos hx hy).le
    have hxw : x = y * (w * w) := by rw [hww]; field_simp
    have hlog : Real.log (x / y) = 2 * Real.log w := by
      rw [← hww, Real.log_mul hw0.ne' hw0.ne']; ring
    have hl := Real.one_sub_inv_le_log_of_pos hw0
    rw [hlog]
    have h1 : x * (2 * (1 - w⁻¹)) ≤ x * (2 * Real.log w) := by
      apply mul_le_mul_of_nonneg_left _ hx.le; linarith
    have h2 : x * (2 * (1 - w⁻¹)) = 2 * y * (w * w) - 2 * y * w := by
      rw [hxw]; field_simp
    nlinarith [sq_nonneg (w - 2), mul_nonneg hy.le (sq_nonneg (w - 2))]
  · simp; linarith

theorem mainP : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {I : Type*} [Fintype I] (u : I → X → ℝ) (uInf : I → ℝ),
    (∀ i, Measurable (u i)) →
    (∀ i, ∀ᵐ x ∂μ, 0 ≤ u i x) →
    (∀ i, 0 < uInf i) →
    (∀ i, Integrable (fun x ↦ entropyDensity (u i x) (uInf i)) μ) →
    ∀ i : I,
    (∫ x, ‖u i x‖ ∂μ) = (∫ x, u i x ∂μ) ∧
    (∫ x, u i x ∂μ) ≤
      2 * ((∑ j, ∫ x, entropyDensity (u j x) (uInf j) ∂μ) + ∑ j, uInf j) := by
  intro X _ μ _ I _ u uInf _ hnn hpos hint i
  constructor
  · apply integral_congr_ae
    filter_upwards [hnn i] with x hx
    simp [Real.norm_eq_abs, abs_of_nonneg hx]
  · have hHnn : ∀ j, 0 ≤ ∫ x, entropyDensity (u j x) (uInf j) ∂μ := by
      intro j
      apply integral_nonneg_of_ae
      filter_upwards [hnn j] with x hx
      exact ent_nonneg _ _ hx (hpos j)
    have hg : Integrable (fun x => 2 * entropyDensity (u i x) (uInf i) + 2 * uInf i) μ :=
      ((hint i).const_mul 2).add (integrable_const _)
    calc ∫ x, u i x ∂μ ≤ ∫ x, (2 * entropyDensity (u i x) (uInf i) + 2 * uInf i) ∂μ := by
          apply integral_mono_of_nonneg (hnn i) hg
          filter_upwards [hnn i] with x hx
          exact pt _ _ hx (hpos i)
      _ = 2 * ∫ x, entropyDensity (u i x) (uInf i) ∂μ + 2 * uInf i := by
          rw [integral_add ((hint i).const_mul 2) (integrable_const _), integral_const_mul,
            integral_const]
          simp
      _ ≤ 2 * ((∑ j, ∫ x, entropyDensity (u j x) (uInf j) ∂μ) + ∑ j, uInf j) := by
          have h1 : ∫ x, entropyDensity (u i x) (uInf i) ∂μ ≤
              ∑ j, ∫ x, entropyDensity (u j x) (uInf j) ∂μ :=
            Finset.single_le_sum (f := fun j => ∫ x, entropyDensity (u j x) (uInf j) ∂μ)
              (fun j _ => hHnn j) (Finset.mem_univ i)
          have h2 : uInf i ≤ ∑ j, uInf j :=
            Finset.single_le_sum (f := uInf) (fun j _ => (hpos j).le) (Finset.mem_univ i)
          linarith


end OMA.S_arxiv_2109_12019

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main :=
  @OMA.S_arxiv_2109_12019.mainP
