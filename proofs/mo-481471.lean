import OMAStatements.S_mo_481471

open OMA.S_mo_481471
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_481471

lemma sup_top {x : ℝ} (hx : x ≠ 0) :
    (⨆ a : ℝ, ENNReal.ofReal |a * x|) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le (fun r => ?_)
  refine le_iSup_of_le ((r : ℝ) / x) ?_
  rw [div_mul_cancel₀ _ hx]
  simp

end OMA.P_mo_481471

theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun a => ?_, fun a => ?_, fun a ω => le_rfl, fun ω => continuous_const,
    fun ω => (continuous_fst : Continuous (fun p : ℝ × ℝ≥0 => p.1)), fun a => ⟨|a|, fun t ω => le_rfl⟩, ?_⟩
  · exact isStoppingTime_const F (1 : ℝ≥0)
  · intro t
    exact @measurable_const ℝ Ω _ (F t) a
  · have hlaw := hB.hasLaw_sub 1 0
    have h0 : P {ω | B 1 ω - B 0 ω = 0} = 0 := by
      have hv : (nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1) ≠ 0 := by
        simp
      have hz : gaussianReal 0 (nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1) {0} = 0 :=
        gaussianReal_absolutelyContinuous 0 hv (by simp)
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton 0)] at hz
      exact hz
    have hae : ∀ᵐ ω ∂P, (⨆ a : ℝ, ENNReal.ofReal |terminal B a ω|) = ⊤ := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hne
      apply hω
      have := OMA.P_mo_481471.sup_top (x := B 1 ω - B 0 ω) hne
      simpa [terminal, integrand, stop] using this
    rw [lintegral_congr_ae hae]
    simp
