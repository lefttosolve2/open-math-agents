import Mathlib

/-!
# A p-group acting on a finite set with size prime to p has a fixed point

The question asks for a proof that if a `p`-group `G` acts on a finite set `X` with `p` not dividing `|X|`,
then some element of `X` is fixed by every element of `G`.
Formalized here: that statement for a `p`-group in the sense of `IsPGroup`.

Source: https://math.stackexchange.com/questions/1256395
-/

namespace OMA.S_mse_1256395

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [MulAction G X] [Finite X], IsPGroup p G →
    ¬ p ∣ Nat.card X → ∃ x : X, ∀ g : G, g • x = x := by
  sorry

end OMA.S_mse_1256395
