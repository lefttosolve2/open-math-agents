import OMAStatements.S_mo_89047

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  let a := ∫ z, X z ∂μ
  let b := ∫ z, Y z ∂μ
  change _ = a*b + ∫ ω, (X ω-a)*(Y ω-b) ∂μ
  have he (ω) : (X ω-a)*(Y ω-b) = (X ω*Y ω - X ω*b) - a*Y ω + a*b := by ring
  simp_rw [he]
  have h₁ : Integrable (fun ω => X ω * Y ω - X ω * b) μ := hXY.sub (hX.mul_const b)
  have h₂ : Integrable (fun ω => X ω * Y ω - X ω * b - a * Y ω) μ := h₁.sub (hY.const_mul a)
  rw [integral_add h₂ (integrable_const (a*b)),
    integral_sub h₁ (hY.const_mul a),
    integral_sub hXY (hX.mul_const b), integral_const_mul, integral_mul_const]
  simp [a,b]
  <;> ring
