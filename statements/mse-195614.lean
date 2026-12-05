import Mathlib

/-!
# A group whose center has order p^2

The question asks whether there is a group `G` with `|Z(G)| = p^2` for a prime `p`.
Formalized here: for every prime `p` there is a group whose center has `p ^ 2` elements.

Source: https://math.stackexchange.com/questions/195614
-/

namespace OMA.S_mse_195614

theorem main : ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G), Nat.card (Subgroup.center G) = p ^ 2 := by
  sorry

end OMA.S_mse_195614
