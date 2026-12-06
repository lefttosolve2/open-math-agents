import OMAStatements.S_mo_284420

/-!
# Proof of MathOverflow 284420 (strongly convex quadratic argmin field)

Completing the square in `y` shows the difference between the objective value at
any `y` and at `-b * x₁ / c` equals `c * (y + b * x₁ / c) ^ 2 ≥ 0`, and
`|(-b * x₂ / c) - (-b * x₁ / c)| = |b / c| * |x₂ - x₁|` follows by factoring
`-(b / c) * (x₂ - x₁)`.
-/

namespace OMA.S_mo_284420_proof

private lemma main_proof : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ _ha hc _hbac
  refine ⟨?_, ?_⟩
  · intro y
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hsq : 0 ≤ c * (y + b * x₁ / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have heq : a * x₁ ^ 2 + 2 * b * x₁ * y + c * y ^ 2 -
        (a * x₁ ^ 2 + 2 * b * x₁ * (-b * x₁ / c) + c * (-b * x₁ / c) ^ 2) =
        c * (y + b * x₁ / c) ^ 2 := by
      field_simp
      ring
    linarith
  · have heq : -b * x₂ / c - (-b * x₁ / c) = -(b / c * (x₂ - x₁)) := by ring
    rw [heq, abs_neg, abs_mul]

end OMA.S_mo_284420_proof

open OMA.S_mo_284420_proof in
theorem OMA.solution : type_of% @OMA.S_mo_284420.main := main_proof
