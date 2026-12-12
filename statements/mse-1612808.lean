import Mathlib

/-!
# |X| is congruent to |X^G| mod p for a p-group G acting on a finite set X

The question asks for a proof that `|X| ≡ |X^G| (mod p)` when a group `G` of order `p^n` acts on a finite set `X`,
where `X^G` is the set of fixed points.
Formalized here: that congruence for a `p`-group in the sense of `IsPGroup`.

Source: https://math.stackexchange.com/questions/1612808
-/

namespace OMA.S_mse_1612808

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [MulAction G X] [Finite X], IsPGroup p G →
    Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p] := by
  sorry

end OMA.S_mse_1612808
