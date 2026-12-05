import OMAStatements.S_mo_284420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ _ hc _
  constructor
  · intro y
    have hid :
        (a*x₁^2 + 2*b*x₁*y + c*y^2) -
          (a*x₁^2 + 2*b*x₁*(-b*x₁/c) + c*(-b*x₁/c)^2)
          = c * (y + b*x₁/c)^2 := by
      field_simp [hc.ne']
      ring
    have hnon : 0 ≤ c * (y + b*x₁/c)^2 :=
      mul_nonneg (le_of_lt hc) (sq_nonneg _)
    linarith
  · rw [show -b*x₂/c - (-b*x₁/c) = -(b/c * (x₂-x₁)) by ring, abs_neg, abs_mul]
