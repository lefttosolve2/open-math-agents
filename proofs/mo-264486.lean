import OMAStatements.S_mo_264486
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _ _ _ _ _ ν μ _ test
  have weak : (∀ f : X →ᵇ ℝ, test f) ↔ Tendsto ν atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.symm
  have cc : (∀ f : X →ᵇ ℝ, HasCompactSupport f → test f) → Tendsto ν atTop (𝓝 μ) := by
    intro h
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    apply le_of_forall_lt_imp_le_of_dense
    intro t ht
    obtain ⟨K, hKG, hK, hmass⟩ := hG.measurableSet.exists_lt_isCompact ht
    obtain ⟨f, hone, hzero, hc, hr⟩ := exists_continuous_one_zero_of_isCompact hK
      hG.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKG)
    have hv : Tendsto (fun n => ∫ x, f x ∂(ν n : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
      h (ofCompactSupport f f.continuous hc) hc
    have hl := (f.continuous.integrable_of_hasCompactSupport hc (μ := (μ : Measure X))).measure_le_integral
      (Eventually.of_forall fun x => (hr x).1) (s := K) (fun _ hx => (hone hx).ge)
    refine hmass.le.trans (hl.trans ?_)
    rw [← (ENNReal.tendsto_ofReal hv).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun _ =>
      integral_le_measure (fun x _ => (hr x).2) (fun _ hx => (hzero hx).le))
  refine ⟨⟨cc, fun h f _ => weak.mpr h f⟩, ⟨?_, fun h f _ => weak.mpr h f⟩, weak, ?_, ?_⟩
  · intro h
    exact cc fun f hf => h f hf.is_zero_at_infty
  · intro f hf
    rw [cocompact_eq_atTop] at hf
    simpa using hf
  · simp
