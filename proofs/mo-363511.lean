import OMAStatements.S_mo_363511
import Mathlib

/-!
For t > 0 the kernel k_t(s) = (1 - exp(-t s)) / t satisfies 0 <= k_t(s) <= min(s, 1/t), and
k_t(s) tends to s as t tends to 0 from the right (derivative of 1 - exp(-t s) at t = 0).
Since s <= 1 + s^2, s is integrable for the second measure, so the integrals of k_t for the
first measure are bounded by the integral of s for the second one. Fatou's lemma then gives
integrability of s for the first measure, dominated convergence gives the limit, and passing
to the limit in the bound gives the final inequality.
-/

open MeasureTheory Filter Topology NNReal OMA.S_mo_363511 in
theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB2 hdom
  have hcoe : Continuous fun s : ℝ≥0 => (s : ℝ) := NNReal.continuous_coe
  have hmeas : ∀ t : ℝ, Measurable fun s : ℝ≥0 => differenceKernel t s := by
    intro t
    exact (by unfold differenceKernel; fun_prop :
      Continuous fun s : ℝ≥0 => differenceKernel t s).measurable
  have hK0 : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, 0 ≤ differenceKernel t s := by
    intro t ht s
    have h1 : -t * (s : ℝ) ≤ 0 := by nlinarith [s.coe_nonneg]
    have h2 := Real.exp_le_one_iff.mpr h1
    exact div_nonneg (by linarith) ht.le
  have hK1 : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, differenceKernel t s ≤ (s : ℝ) := by
    intro t ht s
    unfold differenceKernel
    rw [div_le_iff₀ ht]
    nlinarith [Real.add_one_le_exp (-t * (s : ℝ))]
  have hK3 : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, differenceKernel t s ≤ 1 / t := by
    intro t ht s
    unfold differenceKernel
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-t * (s : ℝ))]) ht.le
  have hK2 : ∀ s : ℝ≥0, Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
    intro s
    have h := (((hasDerivAt_neg (0 : ℝ)).mul_const (s : ℝ)).exp).const_sub 1
    have h2 := h.tendsto_slope_zero_right
    have hv : -(Real.exp (-0 * (s : ℝ)) * (-1 * (s : ℝ))) = (s : ℝ) := by simp
    rw [hv] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [differenceKernel, smul_eq_mul, zero_add, neg_zero, zero_mul, Real.exp_zero,
      sub_self, sub_zero]
    ring
  have hint : ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → ∀ t : ℝ, 0 < t →
      Integrable (fun s : ℝ≥0 => differenceKernel t s) μ := by
    intro μ _ t ht
    refine Integrable.mono' (integrable_const (1 / t)) (hmeas t).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (hK0 t ht s)]
    exact hK3 t ht s
  have hintB : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hB2) hcoe.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    show ‖(s : ℝ)‖ ≤ 1 + (s : ℝ) ^ 2
    rw [Real.norm_of_nonneg s.coe_nonneg]
    nlinarith [sq_nonneg ((s : ℝ) - 1), s.coe_nonneg]
  have hstep : ∀ t : ℝ, 0 < t →
      (∫ s, differenceKernel t s ∂μA) ≤ ∫ s, (s : ℝ) ∂μB := by
    intro t ht
    refine (hdom t ht).trans ?_
    exact integral_mono (hint μB inferInstance t ht) hintB (fun s => hK1 t ht s)
  have hfat : ∫⁻ s, ENNReal.ofReal (s : ℝ) ∂μA ≤ ENNReal.ofReal (∫ s, (s : ℝ) ∂μB) := by
    calc ∫⁻ s, ENNReal.ofReal (s : ℝ) ∂μA
        = ∫⁻ s, liminf (fun t => ENNReal.ofReal (differenceKernel t s)) (𝓝[>] 0) ∂μA :=
          lintegral_congr fun s => ((ENNReal.tendsto_ofReal (hK2 s)).liminf_eq).symm
      _ ≤ liminf (fun t => ∫⁻ s, ENNReal.ofReal (differenceKernel t s) ∂μA) (𝓝[>] 0) :=
          lintegral_liminf_le fun t => (hmeas t).ennreal_ofReal
      _ ≤ ENNReal.ofReal (∫ s, (s : ℝ) ∂μB) := by
          apply liminf_le_of_frequently_le'
          apply Eventually.frequently
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [← ofReal_integral_eq_lintegral_ofReal (hint μA inferInstance t ht)
            (ae_of_all _ fun s => hK0 t ht s)]
          exact ENNReal.ofReal_le_ofReal (hstep t ht)
  have hintA : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA :=
    ⟨hcoe.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => s.coe_nonneg)).mpr
        (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hlim : Tendsto (fun t => ∫ s, differenceKernel t s ∂μA) (𝓝[>] 0)
      (𝓝 (∫ s, (s : ℝ) ∂μA)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => (s : ℝ))
      (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable) ?_ hintA
      (ae_of_all _ hK2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (hK0 t ht s)]
      exact hK1 t ht s
  refine ⟨hintA, hlim, ?_⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hstep t ht
