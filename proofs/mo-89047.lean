import OMAStatements.S_mo_89047

-- Problem: mo-89047
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  have e : ∀ ω, (X ω - ∫ z, X z ∂μ) * (Y ω - ∫ z, Y z ∂μ) = X ω * Y ω - (∫ z, Y z ∂μ) * X ω - (∫ z, X z ∂μ) * Y ω + (∫ z, X z ∂μ) * (∫ z, Y z ∂μ) := fun ω => by ring
  simp_rw [e]
  have i1 : MeasureTheory.Integrable (fun ω => (∫ z, Y z ∂μ) * X ω) μ := hX.const_mul _
  have i2 : MeasureTheory.Integrable (fun ω => (∫ z, X z ∂μ) * Y ω) μ := hY.const_mul _
  have i3 : MeasureTheory.Integrable (fun _ : Ω => (∫ z, X z ∂μ) * (∫ z, Y z ∂μ)) μ := MeasureTheory.integrable_const _
  have i12 : MeasureTheory.Integrable (fun ω => X ω * Y ω - (∫ z, Y z ∂μ) * X ω) μ := hXY.sub i1
  have i123 : MeasureTheory.Integrable (fun ω => X ω * Y ω - (∫ z, Y z ∂μ) * X ω - (∫ z, X z ∂μ) * Y ω) μ := i12.sub i2
  rw [MeasureTheory.integral_add i123 i3, MeasureTheory.integral_sub i12 i2, MeasureTheory.integral_sub hXY i1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
  simp <;> ring
