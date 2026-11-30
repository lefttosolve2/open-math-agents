import Mathlib

/-!
# Perfect matchings of the first-row and first-column bipartite graph

Source: https://arxiv.org/abs/2611.14802, Theorem 2.1.
Authors: Muhammad Waqar Ul Hassan and G. Stacey Staples.

The allowed positions are the first row, the first column, and the
diagonal. A perfect matching is a permutation with all its positions
allowed. Both the number of these permutations and the permanent are n.
-/

namespace OMA.S_arxiv_2611_14802

def Allowed {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ i, σ i = 0 ∨ i = 0 ∨ σ i = i

def biadjacency (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  fun i j => if i = 0 ∨ j = 0 ∨ i = j then 1 else 0

theorem main : ∀ n : ℕ,
    Nat.card {σ : Equiv.Perm (Fin (n + 1)) // Allowed σ} = n + 1 ∧
    (biadjacency n).permanent = n + 1 := by
  sorry

end OMA.S_arxiv_2611_14802