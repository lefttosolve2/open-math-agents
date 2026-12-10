import OMAStatements.S_mo_365958

open OMA.S_mo_365958
open MeasureTheory ProbabilityTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_365958.main := by
  set S : Set ℝ := Set.range ((↑) : ℚ → ℝ) with hSdef
  have hS : volume S = 0 := (Set.countable_range _).measure_zero _
  have h0 : ∀ᵐ y ∂(volume : Measure ℝ), S.indicator (fun _ => (1:ℝ)) y = 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ hS
    intro y hy
    by_contra h
    exact hy (Set.indicator_of_notMem h _)
  have hI : ∀ y ∈ S, S.indicator (fun _ => (1:ℝ)) y = 1 := fun y hy => Set.indicator_of_mem hy _
  refine ⟨fun r y => gaussianPDFReal 0 r.toNNReal y + S.indicator (fun _ => (1:ℝ)) y, ?_, ?_⟩
  · intro t ht
    refine ⟨fun y => add_nonneg (gaussianPDFReal_nonneg _ _ _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _), ?_, ?_⟩
    · exact (integrable_gaussianPDFReal _ _).add ((integrable_zero _ _ _).congr
        (h0.mono fun y hy => hy.symm))
    · intro B _
      have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
      rw [gaussianReal_apply_eq_integral 0 hv B]
      congr 1
      refine integral_congr_ae ?_
      exact (ae_restrict_of_ae h0).mono fun y hy => by simp only [hy, add_zero]
  · refine ⟨1, one_pos, 1, one_pos, ?_⟩
    set p : ℝ → ℝ → ℝ := fun r y => gaussianPDFReal 0 r.toNNReal y + S.indicator (fun _ => (1:ℝ)) y
      with hp
    have hge : ∀ r y, y ∈ S → 1 ≤ p r y := by
      intro r y hy
      simp only [hp, hI y hy]
      linarith [gaussianPDFReal_nonneg 0 r.toNNReal y]
    have h1S : (1:ℝ) ∈ S := ⟨1, by simp⟩
    have key : ∀ x : ℝ, x - 1 ∈ S →
        (∫ s in (0:ℝ)..1, 1 / s * p s 1 * p (1 - s) (x - 1)) = 0 := by
      intro x hx
      apply intervalIntegral.integral_undef
      intro hint
      have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 := by
        refine hint.mono_fun measurable_inv.aestronglyMeasurable ?_
        rw [uIoc_of_le zero_le_one]
        refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
        have hs0 : 0 < s := hs.1
        have hA := hge s 1 h1S
        have hB := hge (1 - s) (x - 1) hx
        simp only [Real.norm_eq_abs]
        rw [abs_of_pos (inv_pos.mpr hs0), one_div]
        rw [abs_of_nonneg (by positivity)]
        calc s⁻¹ = s⁻¹ * 1 * 1 := by ring
          _ ≤ s⁻¹ * p s 1 * p (1 - s) (x - 1) := by
            gcongr
      rcases intervalIntegrable_inv_iff.mp hinv with h | h
      · exact zero_ne_one h
      · exact h (left_mem_uIcc)
    intro htend
    let u : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 1)
    have hu : Tendsto u atTop (nhdsWithin 1 (Iio 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [u] using this
      · show 1 - 1 / ((n:ℝ) + 1) < 1
        have : 0 < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    have hcomp := htend.comp hu
    have hzero : (fun n => (∫ s in (0:ℝ)..1, 1 / s * p s 1 * p (1 - s) (u n - 1))) = fun _ => 0 := by
      funext n
      apply key
      exact ⟨-(1 / ((n:ℚ) + 1)), by simp [u]⟩
    have hc : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds (p 1 1)) := by
      rw [← hzero]; exact hcomp
    have := tendsto_nhds_unique tendsto_const_nhds hc
    linarith [hge 1 1 h1S]
