import Mathlib

/-!
# inf B ≤ inf A ≤ sup A ≤ sup B when A ⊆ B

The question asks for a proof that `A ⊆ B` gives `inf B ≤ inf A ≤ sup A ≤ sup B`.
Formalized here: for sets of reals with `A` nonempty and `B` bounded.

Source: https://math.stackexchange.com/questions/528089
-/

namespace OMA.S_mse_528089

theorem main : ∀ A B : Set ℝ, A ⊆ B → A.Nonempty → BddBelow B → BddAbove B → sInf B ≤ sInf A ∧ sInf A ≤ sSup A ∧ sSup A ≤ sSup B := by
  sorry

end OMA.S_mse_528089
