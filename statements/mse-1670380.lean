import Mathlib

/-!
# x ↦ ⌊(x+1)/2⌋ on ℕ is onto but not one-to-one

The question asks whether `f : ℕ → ℕ`, `f(x) = ⌊(x+1)/2⌋`, is one-one and onto.
Formalized here with natural-number division: not injective, surjective.

Source: https://math.stackexchange.com/questions/1670380
-/

namespace OMA.S_mse_1670380

theorem main : ¬ Function.Injective (fun x : ℕ => (x + 1) / 2) ∧ Function.Surjective (fun x : ℕ => (x + 1) / 2) := by
  sorry

end OMA.S_mse_1670380
