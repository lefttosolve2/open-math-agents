import Mathlib

/-!
# A field extension of degree 1 is trivial

The question asks what can be said about `F` and `K` if `[F:K] = 1`, and whether `F = K`.
Formalized here: for a field extension `F / K` with `Module.finrank K F = 1`, the subalgebra `⊥ : Subalgebra K F` equals `⊤` (every element of `F` comes from `K`).

Source: https://math.stackexchange.com/questions/884882
-/

namespace OMA.S_mse_884882

theorem main : ∀ (K F : Type) [Field K] [Field F] [Algebra K F], Module.finrank K F = 1 → (⊥ : Subalgebra K F) = ⊤ := by
  sorry

end OMA.S_mse_884882
