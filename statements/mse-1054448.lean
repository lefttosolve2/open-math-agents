import Mathlib

/-!
# K_n has n(n-1)/2 edges

The question asks for a proof by induction that the complete graph `K_n` has `n(n-1)/2` edges.
Formalized here: for every `n`, the complete graph `⊤` on `Fin n` has `n * (n - 1) / 2` edges.

Source: https://math.stackexchange.com/questions/1054448
-/

namespace OMA.S_mse_1054448

theorem main : ∀ n : ℕ, (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
  sorry

end OMA.S_mse_1054448
