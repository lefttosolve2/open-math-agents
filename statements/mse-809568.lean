import Mathlib

/-!
# A group of order p^2 has nontrivial center

The question asks for a proof that a finite group of order `p²` has nontrivial center, without the class equation.
Formalized here: for a prime `p` and a finite group `G` with `Fintype.card G = p ^ 2`, `Subgroup.center G` is nontrivial.

Source: https://math.stackexchange.com/questions/809568
-/

namespace OMA.S_mse_809568

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G], Fintype.card G = p ^ 2 → Nontrivial (Subgroup.center G) := by
  sorry

end OMA.S_mse_809568
