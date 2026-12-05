import OMAStatements.S_mo_89047
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  set mX : ℝ := ∫ z, X z ∂μ
  set mY : ℝ := ∫ z, Y z ∂μ
  have h1 : Integrable (fun ω => mY * X ω) μ := hX.const_mul mY
  have h2 : Integrable (fun ω => mX * Y ω) μ := hY.const_mul mX
  have h3 : Integrable (fun _ : Ω => mX * mY) μ := integrable_const _
  have h12 : Integrable (fun ω => X ω * Y ω - mY * X ω) μ := hXY.sub h1
  have h123 : Integrable (fun ω => X ω * Y ω - mY * X ω - mX * Y ω) μ := h12.sub h2
  have heq : (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) =
      ∫ ω, ((X ω * Y ω - mY * X ω - mX * Y ω) + mX * mY) ∂μ := by
    congr 1; ext ω; ring
  rw [heq, integral_add h123 h3, integral_sub h12 h2, integral_sub hXY h1,
    integral_const_mul, integral_const_mul, integral_const]
  simp [Measure.real, measure_univ]
  ring
