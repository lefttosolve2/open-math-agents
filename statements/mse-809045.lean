import Mathlib

/-!
# Existence of a field with p^2 elements

The question asks to show that for a prime `p` there is a field with `p^2` elements.
Formalized here: for every prime `p` there is a type `K` with a `Field` structure whose `Nat.card` is `p ^ 2`.

Source: https://math.stackexchange.com/questions/809045
-/

namespace OMA.S_mse_809045

theorem main : ∀ p : ℕ, p.Prime → ∃ (K : Type) (_ : Field K), Nat.card K = p ^ 2 := by
  sorry

end OMA.S_mse_809045
