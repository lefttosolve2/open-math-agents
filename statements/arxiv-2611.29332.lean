import Mathlib

/-!
# Odd coloring of proper interval graphs

Source: https://arxiv.org/abs/2611.29332, Theorem 5.1.
Authors: Musarof Hossain, Sandeep Kumar, Vikash Tripathi, and
Mirza Galib Anwarul Husain Baig.

The odd chromatic number of a proper interval graph lies between its
clique number and one more than its clique number. We use the equivalent
bi-compatible vertex ordering from the paper. Isolated vertices are
exempt from the neighborhood parity condition.
-/

namespace OMA.S_arxiv_2611_29332

def IsBiCompatible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i j k⦄, i < k → k < j → G.Adj i j → G.Adj i k ∧ G.Adj k j

structure OddColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) where
  color : Fin n → Fin k
  proper : ∀ ⦃u v⦄, G.Adj u v → color u ≠ color v
  oddNeighbor : ∀ v, (∃ u, G.Adj v u) → ∃ c : Fin k,
    Odd (Finset.univ.filter fun u => G.Adj v u ∧ color u = c).card

theorem main :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsBiCompatible G →
    (∀ k, Nonempty (OddColoring G k) → G.cliqueNum ≤ k) ∧
    Nonempty (OddColoring G (G.cliqueNum + 1)) := by
  sorry

end OMA.S_arxiv_2611_29332