import OMAStatements.S_mo_284420

namespace OMA.P_mo_284420

open OMA.S_mo_284420

theorem solution : ∀ a b c x₁ x₂ : ℝ, 0 < a → 0 < c → b^2 < a*c →
    (∀ y : ℝ, a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2 ≤
      a*x₁^2+2*b*x₁*y+c*y^2) ∧
    |-b*x₂/c - (-b*x₁/c)| = |b/c| * |x₂-x₁| := by
  intro a b c x₁ x₂ _ hc _
  constructor
  · intro y
    have hdiff : (a * x₁ ^ 2 + 2 * b * x₁ * y + c * y ^ 2) -
        (a * x₁ ^ 2 + 2 * b * x₁ * (-b * x₁ / c) + c * (-b * x₁ / c) ^ 2) =
        c * (y + b * x₁ / c) ^ 2 := by
      field_simp [hc.ne']
      ring
    have hnn : 0 ≤ c * (y + b * x₁ / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  · have heq : -b * x₂ / c - (-b * x₁ / c) = -(b / c) * (x₂ - x₁) := by
      field_simp [hc.ne']
      ring
    rw [heq, abs_mul, abs_neg]

end OMA.P_mo_284420

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := OMA.P_mo_284420.solution
