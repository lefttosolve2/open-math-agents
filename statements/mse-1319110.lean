import Mathlib

/-!
# In a group of odd order, x ↦ x² is injective

The question: the order of `G` is odd; prove that `f : G → G`, `f(x) = x²`, is injective. Stated for finite groups. If `|G| = 2k + 1`, then `z^{|G|} = 1` gives `(z²)^{k+1} = z^{|G| + 1} = z` for every `z`, so `x² = y²` forces `x = y`.

Source: https://math.stackexchange.com/questions/1319110
-/

namespace OMA.S_mse_1319110

theorem main : ∀ (G : Type) [Group G] [Fintype G], Odd (Fintype.card G) → Function.Injective (fun x : G => x ^ 2) := by
  sorry

end OMA.S_mse_1319110
