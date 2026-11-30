import FormalConjectures.ErdosProblems.«59»

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R2

/--
Reduces the Morris–Saxton `2 ^ O(ex(n; H))` conjecture (`Erdos59.erdos_59.variants.big_o`)
to a pure natural-number exponential bound with `3 ≤ k` (discharging `k ≤ 2`, where every simple
graph is acyclic) and integer constant `C ≥ 1`:
`Erdos59.numFree H n ≤ 2 ^ (C * SimpleGraph.extremalNumber n H)`. Eliminates `ℝ` and `rpow`.
-/
def H1 : Prop :=
  (∀ (k : ℕ) (H : SimpleGraph (Fin k)), 3 ≤ k → ¬ H.IsAcyclic →
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
      Erdos59.numFree H n ≤ 2 ^ (C * SimpleGraph.extremalNumber n H)) →
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (SimpleGraph.extremalNumber n H : ℝ))

def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), 3 ≤ k → ¬ H.IsAcyclic →
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
      Erdos59.numFree H n ≤ 2 ^ (C * SimpleGraph.extremalNumber n H)

theorem main : H1 → H2 → type_of% @Erdos59.erdos_59.variants.big_o :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos59_erdos_59_variants_big_o_R2
