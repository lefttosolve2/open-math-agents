import OMAStatements.S_mo_291092
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_291092.main := by
  intro Ω m μ _ F X _hm _hu _hc T hT hX t Y B A
  have hτ := hT.min_const t
  have hAeq : A = {ω | min (T ω : WithTop ENNReal) (t : WithTop ENNReal) = t} := by
    ext ω
    simp [A]
  have hAm : MeasurableSet[hτ.measurableSpace] A := by
    rw [hAeq]; exact hτ.measurableSet_eq' t
  have h1 := condExp_indicator (μ := μ) hX hAm
  have h2 := condExp_stopping_time_ae_eq_restrict_eq (f := Y) (μ := μ) hτ t
  have h3 : A.indicator (μ[Y | hτ.measurableSpace]) =ᵐ[μ] A.indicator (μ[Y | F t]) := by
    have hAm0 : MeasurableSet A := hτ.measurableSpace_le _ hAm
    rw [← hAeq] at h2
    rw [Filter.EventuallyEq, ae_restrict_iff' hAm0] at h2
    filter_upwards [h2] with ω hω
    by_cases h : ω ∈ A
    · simp [Set.indicator_of_mem h, hω h]
    · simp [Set.indicator_of_notMem h]
  filter_upwards [h1.trans h3] with ω hω
  exact congrArg (B.indicator Y ω + ·) hω
