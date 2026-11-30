import Mathlib

/-!
# Stability of a scalar interval

In the n = 1 case of the first question, the sole eigenvalue is the single
matrix entry. For a nonempty real interval, every matrix is Hurwitz stable
exactly when the upper endpoint is negative.

Source: https://mathoverflow.net/questions/412588
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_412588

theorem main : ∀ l u : ℝ, l ≤ u →
    ((∀ x : ℝ, l ≤ x → x ≤ u → x < 0) ↔ u < 0) := by sorry

end OMA.S_mo_412588