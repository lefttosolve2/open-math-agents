import Mathlib

/-!
# For r coprime to n, s ↦ sr is an automorphism of ℤₙ

The question: for `r` relatively prime to `n`, prove that `α(s) = sr mod n` is an automorphism of `ℤₙ`. Stated as: `α` is additive and bijective on `ZMod n`. `r` is a unit mod `n`, and multiplying by its inverse undoes `α`.

Source: https://math.stackexchange.com/questions/1790674
-/

namespace OMA.S_mse_1790674

theorem main : ∀ n r : ℕ, Nat.Coprime r n → (∀ s t : ZMod n, (s + t) * (r : ZMod n) = s * r + t * r) ∧ Function.Bijective (fun s : ZMod n => s * (r : ZMod n)) := by
  sorry

end OMA.S_mse_1790674
