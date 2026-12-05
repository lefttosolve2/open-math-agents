import OMAStatements.S_mo_467391
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  refine ⟨fun ξ => ?_, fun hc => ?_⟩
  · apply MeasureTheory.integral_eq_zero_of_ae
    have hne : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with x hx
    simp [f, hx]
  · have h1 : IsClosed {x : ℝ | f x = 0} := isClosed_eq hc continuous_const
    have h2 : {x : ℝ | f x = 0} = {0}ᶜ := by
      ext x
      by_cases hx : x = 0
      · simp [f, hx]
      · simp [f, hx]
    rw [h2, isClosed_compl_iff] at h1
    exact not_isOpen_singleton (0:ℝ) h1
