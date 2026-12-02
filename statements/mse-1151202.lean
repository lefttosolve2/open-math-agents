import Mathlib

/-!
# S and its power set are not equinumerous

The question asks to show that `S` and `2^S` are not equinumerous.
Formalized here as the absence of a bijection `S → Set S` for any type `S` (Cantor).

Source: https://math.stackexchange.com/questions/1151202
-/

namespace OMA.S_mse_1151202

theorem main : ∀ S : Type, ¬ ∃ f : S → Set S, Function.Bijective f := by
  sorry

end OMA.S_mse_1151202
