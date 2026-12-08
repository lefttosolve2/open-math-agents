import Mathlib

/-!
# Clique density of the Erdos-Renyi random graph G(n, p)
Source: https://mathoverflow.net/questions/275935

The asker knows the clique density theorem (Reiher) for deterministic graphs and asks what is
known about the density of cliques in random graphs. We model the binomial random graph
`G(n, p)` on the vertex set `Fin n` as the product measure over all unordered pairs
(`Sym2 (Fin n)`) of independent Bernoulli(`p`) coordinates (an `ω` assigns `true` to the edges
present; diagonal pairs are never looked at). The `r`-clique density of `ω` is the number of
`r`-element vertex sets all of whose pairs are edges, divided by `choose n r`.

Claim (the answer for fixed `p` and clique size `r >= 2`): the expected `r`-clique density is
exactly `p ^ (r choose 2)` for every `n >= r`, and the density is concentrated at that value:
for every `eps > 0` the probability that the density deviates from `p ^ (r choose 2)` by at
least `eps` tends to `0` as `n -> infinity` (a Chebyshev / second moment argument).
This is the classical "random graphs are quasirandom for cliques" fact.
-/

namespace OMA.S_mo_275935

open MeasureTheory Filter Topology

/-- The Bernoulli(`p`) measure on `Bool` (`true` with probability `p`). -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The law of the binomial random graph `G(n, p)`: independent Bernoulli(`p`) edges. -/
noncomputable def gnp (n : ℕ) (p : ℝ) : Measure (Sym2 (Fin n) → Bool) :=
  Measure.pi (fun _ => bern p)

/-- Number of `r`-cliques of the graph encoded by `ω`. -/
noncomputable def cliqueCount (n r : ℕ) (ω : Sym2 (Fin n) → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter
    (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ω s(a, b) = true)).card

/-- The `r`-clique density: `r`-cliques divided by the number of `r`-sets. -/
noncomputable def cliqueDensity (n r : ℕ) (ω : Sym2 (Fin n) → Bool) : ℝ :=
  (cliqueCount n r ω : ℝ) / (n.choose r : ℝ)

theorem main : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ r : ℕ, 2 ≤ r →
    (∀ n : ℕ, r ≤ n →
      ∫ ω, cliqueDensity n r ω ∂(gnp n p) = p ^ (r.choose 2)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => gnp n p {ω | ε ≤ |cliqueDensity n r ω - p ^ (r.choose 2)|})
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_275935
