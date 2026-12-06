import OMAStatements.S_mo_89047
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  let mx := ∫ ω, X ω ∂μ
  let my := ∫ ω, Y ω ∂μ
  have h1 : Integrable (fun ω => X ω * my) μ := hX.mul_const my
  have h2 : Integrable (fun ω => mx * Y ω) μ := hY.const_mul mx
  have h3 : Integrable (fun ω : Ω => mx * my) μ := integrable_const _
  have heq : (fun ω => (X ω - mx) * (Y ω - my)) =
      (fun ω => ((X ω*Y ω - X ω*my) - mx*Y ω) + mx*my) := by
    funext ω; ring
  change (∫ ω, X ω * Y ω ∂μ) = mx * my + ∫ ω, (X ω - mx) * (Y ω - my) ∂μ
  have ha := integral_add ((hXY.sub h1).sub h2) h3
  have hb := integral_sub (hXY.sub h1) h2
  have hc := integral_sub hXY h1
  simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
  rw [heq, ha, hb, hc]
  simp only [integral_mul_const, integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]
  change _ = mx * my + ((_ - mx * my) - mx * my + mx * my)
  ring