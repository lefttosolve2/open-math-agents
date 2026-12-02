import Mathlib

/-!
# Number of multisets of size n from a k-element set

The question asks how the formula `C(n + k - 1, n)` for the number of multisets of cardinality `n` from a set of size `k` is derived.
Formalized here: for a finite type `α` with `k` elements, the number of multisets of size `n` (`Sym α n`) is `(k + n - 1).choose n`.

Source: https://math.stackexchange.com/questions/2473862
-/

namespace OMA.S_mse_2473862

theorem main : ∀ (α : Type) [Fintype α] (n : ℕ) [Fintype (Sym α n)], Fintype.card (Sym α n) = (Fintype.card α + n - 1).choose n := by
  sorry

end OMA.S_mse_2473862
