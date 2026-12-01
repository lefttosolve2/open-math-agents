import Mathlib

namespace OMA.S_mo_194964

/-- In the classical order-one case of MathOverflow 194964, continuity of
the vector field alone does not preserve the nonnegative orthant: the
constant field `(-1,0,0,0)` has a solution starting at zero which immediately
leaves it. Fractional derivatives of orders strictly below one are not
formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∃ x : ℝ → Fin 4 → ℝ,
    (∀ t : ℝ, ∀ i : Fin 4,
      HasDerivAt (fun s : ℝ => x s i) (if i = 0 then -1 else 0) t) ∧
    (∀ i, 0 ≤ x 0 i) ∧ (∀ t : ℝ, 0 < t → ∃ i, x t i < 0) := by
  sorry

end OMA.S_mo_194964