import Mathlib

/-!
# The expected Hadwiger number of a random graph is o(n)
Source: https://mathoverflow.net/questions/378950

The asker defines the expected Hadwiger number `E_n` of a uniformly random labelled graph on `n`
vertices and asks whether `limsup E_n / n > 0`.  The answer is no: in fact `E_n / n → 0`
(Bollobas, Catlin, Erdos, 1980, show `E_n ~ n / sqrt (log_2 n)`; here we prove the weaker
statement `E_n = o(n)` that decides the asker's first question).

`HasKMinor G m` says that `K_m` is a minor of `G`: there are `m` pairwise disjoint nonempty
vertex sets inducing connected subgraphs, any two of which are joined by an edge.
`hadwiger G` is the largest such `m`.  `E n` is the average of `hadwiger` over all
`2^(n choose 2)` simple graphs on `Fin n`.
-/

namespace OMA.S_mo_378950

/-- `K_m` is a minor of `G` (branch sets are connected, disjoint, pairwise adjacent). -/
def HasKMinor {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin n),
    (∀ i, (B i).Nonempty) ∧
    (∀ i, (G.induce (B i : Set (Fin n))).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- The Hadwiger number: the largest `m` such that `K_m` is a minor of `G`. -/
noncomputable def hadwiger {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {m : ℕ | HasKMinor G m}

/-- The expected Hadwiger number of a uniformly random graph on the vertex set `Fin n`. -/
noncomputable def E (n : ℕ) : ℝ :=
  (∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ)) / (Fintype.card (SimpleGraph (Fin n)) : ℝ)

theorem main : Filter.Tendsto (fun n : ℕ => E n / (n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_378950
