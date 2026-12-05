import Mathlib

/-!
# An infinite set has a bijection with no periodic points

The question asks to prove that for an infinite set `X` there is a bijection `f : X → X` with `fⁿ(x) ≠ x` for every `x ∈ X` and every `n > 0`.
Formalized here for an infinite type `X`.

Source: https://math.stackexchange.com/questions/768574
-/

namespace OMA.S_mse_768574

theorem main : ∀ (X : Type) [Infinite X], ∃ f : X → X, Function.Bijective f ∧ ∀ x : X, ∀ n : ℕ, 0 < n → f^[n] x ≠ x := by
  sorry

end OMA.S_mse_768574
