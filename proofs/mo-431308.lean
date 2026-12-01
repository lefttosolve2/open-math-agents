import OMAStatements.S_mo_431308
open MeasureTheory Set Filter
open scoped Topology
namespace OMA
noncomputable def K : ℕ → ℝ → ℂ := fun _ => (Ico (1/2 : ℝ) 1).indicator (fun _ => 2)
lemma ki (n : ℕ) : IntegrableOn (K n) (Ico (0:ℝ) 1) := by
  apply Integrable.indicator
  · exact integrableOn_const (by simp [Real.volume_Ico])
  · exact measurableSet_Ico
lemma kval (n : ℕ) : (∫ t in Ico (0:ℝ) 1, K n t) = 1 := by
  rw [K, integral_indicator measurableSet_Ico]
  rw [Measure.restrict_restrict measurableSet_Ico]
  have h : Ico (1/2:ℝ) 1 ∩ Ico (0:ℝ) 1 = Ico (1/2:ℝ) 1 := by
    apply inter_eq_left.mpr
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [h, integral_const]
  norm_num [Measure.real, Real.volume_Ico]
lemma kt (n : ℕ) (δ : ℝ) : OMA.S_mo_431308.tail K n δ = 0 := by
  unfold OMA.S_mo_431308.tail
  have he : (fun t => ‖K n t‖) =ᵐ[volume.restrict (Ico (0:ℝ) 1 ∩ {t | δ < |t| ∧ |t| < 1/2})] (fun _ => 0) := by
    apply ae_restrict_of_forall_mem
    · exact measurableSet_Ico.inter (by measurability)
    intro t ht
    have hn : t ∉ Ico (1/2:ℝ) 1 := by
      intro hh
      have := ht.2.2
      rw [abs_of_nonneg ht.1.1] at this
      linarith [hh.1]
    change ‖(Ico (1/2:ℝ) 1).indicator (fun _ => (2:ℂ)) t‖ = 0
    rw [indicator_of_notMem hn, norm_zero]
  rw [integral_congr_ae he, integral_zero]
end OMA
theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨OMA.K, 1/2, ?_, by norm_num, ?_⟩
  · refine ⟨OMA.ki, OMA.kval, ⟨2, ?_⟩, ?_⟩
    · intro n
      have hb : ∀ t, ‖OMA.K n t‖ ≤ (2:ℝ) := by
        intro t
        change ‖(Ico (1/2:ℝ) 1).indicator (fun _ => (2:ℂ)) t‖ ≤ 2
        by_cases h : t ∈ Ico (1/2:ℝ) 1
        · rw [indicator_of_mem h]; norm_num
        · rw [indicator_of_notMem h]; norm_num
      calc
        _ ≤ ∫ t in Ico (0:ℝ) 1, (2:ℝ) := integral_mono_ae (OMA.ki n).norm (integrableOn_const (by simp [Real.volume_Ico])) (Filter.Eventually.of_forall hb)
        _ = 2 := by norm_num [setIntegral_const, Measure.real, Real.volume_Ico]
    · intro δ hδ
      simpa only [OMA.kt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · intro δ hδ
    simpa only [OMA.kt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
