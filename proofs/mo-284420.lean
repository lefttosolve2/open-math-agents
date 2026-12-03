import OMAStatements.S_mo_284420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ ha hc hb
  refine ⟨fun y => ?_, ?_⟩
  · have hc0 : c ≠ 0 := hc.ne'
    have key : a*x₁^2+2*b*x₁*y+c*y^2 - (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2) = c*(y + b*x₁/c)^2 := by
      field_simp; ring
    nlinarith [mul_nonneg hc.le (sq_nonneg (y + b*x₁/c))]
  · rw [← abs_mul, ← abs_neg]; congr 1; field_simp; ring
