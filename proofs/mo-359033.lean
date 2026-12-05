import OMAStatements.S_mo_359033
import Mathlib

namespace OMA.S_mo_359033

open MeasureTheory
open scoped ENNReal

theorem sol : type_of% @main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _
  set S := π.support with hS
  have hcl : IsClosed S := Measure.isClosed_support
  have hcont : Continuous (fun z : X × Y => min 1 (Metric.infEDist z S)) :=
    continuous_const.min Metric.continuous_infEDist
  have hzero : ∀ z, min 1 (Metric.infEDist z S) = 0 ↔ z ∈ S := by
    intro z
    rw [← hcl.closure_eq, Metric.mem_closure_iff_infEDist_zero, hcl.closure_eq]
    constructor
    · intro h
      rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 one_ne_zero
      · exact h1
    · intro h; simp [h]
  refine ⟨fun z => min 1 (Metric.infEDist z S), hcont, fun z => min_le_left _ _, hzero, ?_⟩
  have hmeas := hcont.measurable
  have hπ : ∫⁻ z, min 1 (Metric.infEDist z S) ∂π = 0 := by
    rw [lintegral_eq_zero_iff hmeas]
    have : π Sᶜ = 0 := Measure.measure_compl_support
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with z hz
    simpa using (hzero z).mpr (by simpa using hz)
  intro γ _
  refine ⟨by rw [hπ]; exact zero_le, ?_⟩
  rw [hπ, lintegral_eq_zero_iff hmeas]
  have hset : {z | ¬ (min 1 (Metric.infEDist z S) = 0)} = Sᶜ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; rw [hzero z]
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  rw [hset]

end OMA.S_mo_359033

theorem OMA.solution : type_of% @OMA.S_mo_359033.main := OMA.S_mo_359033.sol
