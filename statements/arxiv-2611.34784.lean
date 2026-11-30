import Mathlib

/-!
# Orbits of finite deterministic systems

Source: https://arxiv.org/abs/2611.34784, Proposition 1.

Every orbit of a deterministic map on a finite state space has a transient followed
by a positive period.
-/

namespace OMA.S_arxiv_2611_34784

theorem main : ∀ (α : Type) [Finite α] (f : α → α) (x : α),
    ∃ t p : ℕ, 0 < p ∧ f^[t + p] x = f^[t] x := by
  sorry

end OMA.S_arxiv_2611_34784