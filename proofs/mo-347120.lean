import OMAStatements.S_mo_347120
open MeasureTheory Filter Topology

namespace D7Kernel347120

lemma whole : ∀ {X : Type} [MetricSpace X] {_ : MeasurableSpace X}
    (μ : Measure X) (K : X → Lp ℝ 1 μ) (M : ℝ), (∀ x, ‖K x‖ ≤ M) →
    ∀ (f : X → ℝ) (C : ℝ), 0 ≤ C → AEStronglyMeasurable f μ →
      (∀ᵐ y ∂μ, ‖f y‖ ≤ C) →
      let T (x : X) := ∫ y, K x y * f y ∂μ
      (∀ x, ‖T x‖ ≤ M * C) ∧
      (Continuous K → Continuous T) ∧
      (UniformContinuous K → UniformContinuous T) ∧
      (Tendsto K (cocompact X) (𝓝 0) → Tendsto T (cocompact X) (𝓝 0)) := by
  intro X _ _ μ K M hK f C hC hf hfb
  let Φ : Lp ℝ 1 μ → ℝ := fun u => ∫ y, u y * f y ∂μ
  have hi (u : Lp ℝ 1 μ) : Integrable (fun y => u y * f y) μ :=
    (L1.integrable_coeFn u).mul_bdd hf hfb
  have hb (u : Lp ℝ 1 μ) : ‖Φ u‖ ≤ C * ‖u‖ := by
    calc
      ‖Φ u‖ ≤ ∫ y, ‖u y * f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * ‖u y‖ ∂μ := by
        apply integral_mono_ae (hi u).norm ((L1.integrable_coeFn u).norm.const_mul C)
        filter_upwards [hfb] with y hy
        rw [norm_mul]
        nlinarith [norm_nonneg (u y)]
      _ = C * ‖u‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]
  have hsub (u v : Lp ℝ 1 μ) : Φ u - Φ v = Φ (u - v) := by
    change (∫ y, u y * f y ∂μ) - (∫ y, v y * f y ∂μ) = ∫ y, (u-v) y * f y ∂μ
    rw [← integral_sub (hi u) (hi v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with y hy
    change (u y * f y - v y * f y) = (u-v) y * f y
    rw [hy, Pi.sub_apply]
    ring
  have hlip : LipschitzWith ⟨C, hC⟩ Φ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, hsub, dist_eq_norm]
    exact hb (u-v)
  have hz : Φ 0 = 0 := by
    have h := hb 0
    simp only [norm_zero, mul_zero, norm_le_zero_iff] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hb (K x)).trans (by nlinarith [hK x])
  · intro hc
    exact hlip.continuous.comp hc
  · intro hu
    exact hlip.uniformContinuous.comp hu
  · intro ht
    change Tendsto (Φ ∘ K) (cocompact X) (𝓝 0)
    simpa only [hz] using (hlip.continuous.tendsto (0 : Lp ℝ 1 μ)).comp ht

end D7Kernel347120

theorem OMA.solution : type_of% @OMA.S_mo_347120.main := D7Kernel347120.whole
