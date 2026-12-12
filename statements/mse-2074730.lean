import Mathlib

/-!
# An injection from n into m forces n <= m

The question asks for a proof that if there is an injection from the set `n` into the set `m` then `n ≤ m`.
Formalized here: for natural numbers `n m`, an injective map `Fin n → Fin m` gives `n ≤ m`.

Source: https://math.stackexchange.com/questions/2074730
-/

namespace OMA.S_mse_2074730

theorem main : ∀ n m : ℕ, (∃ f : Fin n → Fin m, Function.Injective f) → n ≤ m := by
  sorry

end OMA.S_mse_2074730
