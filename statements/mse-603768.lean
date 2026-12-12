import Mathlib

/-!
# f(A) ∩ f(B) is not always a subset of f(A ∩ B)

The question asks whether `f(A) ∩ f(B) ⊆ f(A ∩ B)` always holds. It does not (it needs injectivity).
Formalized here: the inclusion fails for some function `f : ℕ → ℕ` and sets `A, B`.

Source: https://math.stackexchange.com/questions/603768
-/

namespace OMA.S_mse_603768

theorem main : ¬ ∀ (f : ℕ → ℕ) (A B : Set ℕ), f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
  sorry

end OMA.S_mse_603768
