import OMAStatements.S_mo_89047

namespace OMA.P_mo_89047

open OMA.S_mo_89047 MeasureTheory

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ),
    (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) +
      ∫ ω, (X ω - ∫ z, X z ∂μ) * (Y ω - ∫ z, Y z ∂μ) ∂μ := by
  intro Ω _ μ _ X Y hX hY hXY
  set mx := ∫ z, X z ∂μ
  set my := ∫ z, Y z ∂μ
  have hexpand : (fun ω => (X ω - mx) * (Y ω - my)) =
      fun ω => (X ω * Y ω - my * X ω) - (mx * Y ω - mx * my) := by
    ext ω; ring
  rw [hexpand]
  have h1 : Integrable (fun ω => X ω * Y ω - my * X ω) μ := hXY.sub (hX.const_mul my)
  have h2 : Integrable (fun ω => mx * Y ω - mx * my) μ :=
    (hY.const_mul mx).sub (integrable_const (mx * my))
  rw [integral_sub h1 h2, integral_sub hXY (hX.const_mul my),
    integral_sub (hY.const_mul mx) (integrable_const (mx * my)),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  dsimp only [mx, my]
  ring

end OMA.P_mo_89047

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := OMA.P_mo_89047.solution
