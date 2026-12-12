import Mathlib

/-!
# A group of odd order has only the trivial homomorphism to ℝˣ

The question: if `G` is a finite group of odd order, show that the only homomorphism `G → ℝˣ` is the trivial one. For `g ∈ G`, `f(g)^|G| = 1` with `|G|` odd; then `|f(g)| = 1`, and `f(g) = −1` would give `(−1)^|G| = −1`, so `f(g) = 1`.

Source: https://math.stackexchange.com/questions/2996386
-/

namespace OMA.S_mse_2996386

theorem main : ∀ (G : Type) [Group G] [Fintype G], Odd (Fintype.card G) → ∀ f : G →* ℝˣ, f = 1 := by
  sorry

end OMA.S_mse_2996386
