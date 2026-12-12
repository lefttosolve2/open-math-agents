import Mathlib

/-!
# A group of order p^2 is abelian

The question asks to prove that a group `G` of order `p²` (`p` prime) with `|Z(G)| > 1` is abelian.
Formalized here: for a prime `p`, a group with `Nat.card G = p ^ 2` and a nontrivial center has `a * b = b * a` for all `a b`.

Source: https://math.stackexchange.com/questions/1087671
-/

namespace OMA.S_mse_1087671

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], Nat.card G = p ^ 2 → Nontrivial (Subgroup.center G) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1087671
