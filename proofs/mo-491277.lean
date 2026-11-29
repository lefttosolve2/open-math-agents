import OMAStatements.S_mo_491277
import Mathlib

open OMA.S_mo_491277

theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n A _ hfr B _
  have hb : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc B, ‖A.indicator (fun _ => (1 : ℝ)) x‖ ≤ C := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hc : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
      ContinuousAt (A.indicator (fun _ => (1 : ℝ))) x := by
    have h0 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
        x ∉ frontier A := MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hfr
    filter_upwards [h0] with x hx
    exact continuousOn_const.continuousAt_indicator hx
  exact BoxIntegral.integrable_of_bounded_and_ae_continuous (l := BoxIntegral.IntegrationParams.Riemann) hb
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) hc
