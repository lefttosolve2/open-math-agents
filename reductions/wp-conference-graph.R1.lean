import OMAStatements.S_wp_conference_graph

/-!
# Reduction wp-conference-graph.R1: prime powers (Paley graphs) and the rest

For a prime power `v ≡ 1 (mod 4)` the Paley graph on `𝔽_v` is a conference graph, and every prime power
`≡ 1 (mod 4)` is a sum of two squares. The open part of the question is `v` that are not prime powers
(the first is `45`). So:

* `H1`: `v` a prime power;
* `H2`: `v` not a prime power.
-/

namespace OMA.R_wp_conference_graph_R1

open SimpleGraph

open scoped Classical in
/-- Prime powers `v ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → IsPrimePow v → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

open scoped Classical in
/-- `v ≡ 1 (mod 4)`, a sum of two squares, not a prime power. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → ¬ IsPrimePow v → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ∃ G : SimpleGraph (Fin v), G.IsSRGWith v ((v - 1) / 2) ((v - 5) / 4) ((v - 1) / 4)

theorem main : H1 → H2 → type_of% @OMA.S_wp_conference_graph.main := by
  intro h1 h2 v hv h4 hs
  by_cases hpp : IsPrimePow v
  · exact h1 v hv h4 hpp hs
  · exact h2 v hv h4 hpp hs

end OMA.R_wp_conference_graph_R1
