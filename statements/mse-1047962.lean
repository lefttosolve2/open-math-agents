import Mathlib

/-!
# f ∘ g = id but g ∘ f ≠ id

The question asks whether there can be functions `f, g` with `f ∘ g = id` and `g ∘ f ≠ id`.
Formalized here: there exist `f g : ℕ → ℕ` with `f ∘ g = id` and `g ∘ f ≠ id`.

Source: https://math.stackexchange.com/questions/1047962
-/

namespace OMA.S_mse_1047962

theorem main : ∃ f g : ℕ → ℕ, f ∘ g = id ∧ g ∘ f ≠ id := by
  sorry

end OMA.S_mse_1047962
