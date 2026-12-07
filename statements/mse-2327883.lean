import Mathlib

/-!
# Shifting both roots of ax² + 2bx + c by δ preserves (b² − ac)/a²

The question: if `α, β` are the roots of `ax² + 2bx + c = 0` and `α + δ, β + δ` those of `Ax² + 2Bx + C = 0`, prove `(b² − ac)/a² = (B² − AC)/A²`. "Roots" is read with multiplicity, as the factorizations `a(x − α)(x − β)` and `A(x − α − δ)(x − β − δ)`, with `a, A ≠ 0`. Comparing coefficients, `b = −a(α + β)/2` and `c = aαβ`, so both sides equal `(α − β)²/4`.

Source: https://math.stackexchange.com/questions/2327883
-/

namespace OMA.S_mse_2327883

theorem main : ∀ a b c A B C α β δ : ℝ, a ≠ 0 → A ≠ 0 → (∀ x, a * x ^ 2 + 2 * b * x + c = a * (x - α) * (x - β)) → (∀ x, A * x ^ 2 + 2 * B * x + C = A * (x - (α + δ)) * (x - (β + δ))) → (b ^ 2 - a * c) / a ^ 2 = (B ^ 2 - A * C) / A ^ 2 := by
  sorry

end OMA.S_mse_2327883
