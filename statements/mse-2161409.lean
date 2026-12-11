import Mathlib

/-!
# For countable A ⊆ ℝ, ℝ and ℝ ∖ A are equinumerous

The question: if `A` is a countable subset of `ℝ`, show `ℝ ∼ ℝ ∖ A`. Formalized as the existence of a bijection between `ℝ` and `ℝ ∖ A`. The set `A` has cardinality at most `ℵ₀ < 𝔠`, so its complement in the infinite set `ℝ` has the cardinality of `ℝ`.

Source: https://math.stackexchange.com/questions/2161409
-/

namespace OMA.S_mse_2161409

theorem main : ∀ A : Set ℝ, A.Countable → Nonempty (ℝ ≃ ↥(Set.univ \ A)) := by
  sorry

end OMA.S_mse_2161409
