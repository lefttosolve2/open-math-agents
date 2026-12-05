import OMAStatements.S_mo_140950
import Mathlib

open MeasureTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hcase
  have hfin : IsFiniteMeasure μ := by
    show IsFiniteMeasure (volume.restrict (Set.Icc 0 T))
    infer_instance
  constructor
  · intro H
    have hconst : ∀ u : V, ∀ᵐ t ∂μ, R t u = 0 := fun u => H (fun _ => u) (memLp_const u)
    have hzero : ∀ᵐ t ∂μ, R t = 0 := by
      rcases hcase with hsep | hmeas
      · have := hsep
        have h1 : ∀ᵐ t ∂μ, ∀ k : ℕ, R t (denseSeq V k) = 0 :=
          ae_all_iff.mpr fun k => hconst _
        filter_upwards [h1] with t ht
        have h2 : ⇑(R t) = fun _ => (0 : ℝ) :=
          Continuous.ext_on (denseRange_denseSeq V) (R t).continuous continuous_const
            (by rintro _ ⟨k, rfl⟩; exact ht k)
        exact ContinuousLinearMap.ext fun x => congrFun h2 x
      · obtain ⟨c, hc, hSc⟩ := hmeas.stronglyMeasurable_mk.isSeparable_range
        have hu : ∀ ψ : V →L[ℝ] ℝ, ∃ u : V, ψ ≠ 0 → ‖u‖ < 1 ∧ ‖ψ‖ / 2 < ‖ψ u‖ := by
          intro ψ
          by_cases hψ : ψ = 0
          · exact ⟨0, fun h => absurd hψ h⟩
          · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
            obtain ⟨u, hu1, hu2⟩ := ψ.exists_lt_apply_of_lt_opNorm (half_lt_self hpos)
            exact ⟨u, fun _ => ⟨hu1, hu2⟩⟩
        choose u hu using hu
        have h1 : ∀ᵐ t ∂μ, ∀ ψ ∈ c, R t (u ψ) = 0 :=
          (ae_ball_iff hc).mpr fun ψ _ => hconst _
        filter_upwards [h1, hmeas.ae_eq_mk] with t ht hEq
        by_contra hne
        have hpos : 0 < ‖R t‖ := norm_pos_iff.mpr hne
        have hmem : R t ∈ closure c := hSc ⟨t, hEq.symm⟩
        obtain ⟨ψ, hψc, hψ⟩ := Metric.mem_closure_iff.mp hmem (‖R t‖ / 4) (by positivity)
        rw [dist_eq_norm] at hψ
        have hψnorm : 3 * ‖R t‖ / 4 < ‖ψ‖ := by
          have := norm_sub_norm_le (R t) ψ
          linarith
        have hψne : ψ ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hψnorm
          linarith
        obtain ⟨hu1, hu2⟩ := hu ψ hψne
        have h3 : ‖(R t - ψ) (u ψ)‖ ≤ ‖R t - ψ‖ * ‖u ψ‖ := (R t - ψ).le_opNorm _
        have h4 : (R t - ψ) (u ψ) = - ψ (u ψ) := by
          simp [ht ψ hψc]
        rw [h4, norm_neg] at h3
        have h5 : ‖R t - ψ‖ * ‖u ψ‖ ≤ ‖R t - ψ‖ * 1 :=
          mul_le_mul_of_nonneg_left hu1.le (norm_nonneg _)
        linarith
    refine ⟨toMeasurable μ {t | R t ≠ 0}, measurableSet_toMeasurable _ _, ?_, ?_⟩
    · rw [measure_toMeasurable]
      exact ae_iff.mp hzero
    · intro t ht v
      have h0 : R t = 0 := by
        by_contra h
        exact ht (subset_toMeasurable μ _ h)
      rw [h0]
      rfl
  · rintro ⟨N, -, hN0, hN⟩ v -
    rw [ae_iff]
    exact measure_mono_null (fun t ht => by_contra fun hN' => ht (hN t hN' (v t))) hN0
