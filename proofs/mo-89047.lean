import OMAStatements.S_mo_89047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  generalize ha : ∫ z, X z ∂μ = a
  generalize hb : ∫ z, Y z ∂μ = b
  have e : (fun ω => (X ω - a) * (Y ω - b)) = fun ω => X ω * Y ω - a * Y ω - b * X ω + a * b := by
    funext ω; ring
  have i1 : MeasureTheory.Integrable (fun ω => a * Y ω) μ := hY.const_mul a
  have i2 : MeasureTheory.Integrable (fun ω => b * X ω) μ := hX.const_mul b
  have i3 : MeasureTheory.Integrable (fun _ : Ω => a * b) μ := MeasureTheory.integrable_const _
  have j1 : MeasureTheory.Integrable (fun ω => X ω * Y ω - a * Y ω) μ := hXY.sub i1
  have j2 : MeasureTheory.Integrable (fun ω => X ω * Y ω - a * Y ω - b * X ω) μ := j1.sub i2
  rw [e, MeasureTheory.integral_add j2 i3, MeasureTheory.integral_sub j1 i2,
    MeasureTheory.integral_sub hXY i1, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, ha, hb]
  simp
  ring
