import Mathlib

/-!
# Bondy's small cycle double cover conjecture

Source: https://arxiv.org/abs/2506.10604
Credit: @tushargupta-hy
-/

namespace OMA.S_bondy_small_cycle_double_cover

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∃ (k : ℕ) (v : Fin k → Fin n) (C : (i : Fin k) → G.Walk (v i) (v i)),
        k ≤ n - 1 ∧ (∀ i, (C i).IsCycle) ∧
        ∀ e ∈ G.edgeSet, Nat.card {i : Fin k // e ∈ (C i).edgeSet} = 2 := by
  sorry

end OMA.S_bondy_small_cycle_double_cover
