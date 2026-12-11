import FormalConjectures.ErdosProblems.«138»

-- Reduction Erdos138.erdos_138.variants.quotient.R3 of Erdős Problem 138 (quotient variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Multiplicative-Ratio Equivalence Reduction of Erdős Problem 138 (Quotient Variant)

Reduces `Filter.atTop.Tendsto (fun k => ((Erdos138.W (k + 1) : ℚ) / (Erdos138.W k))) Filter.atTop`
losslessly to pure-`ℕ` multiplicative growth without `ℚ` or `Filter.Tendsto`:

1. `H1`: **Exact Pure-`ℕ` / `ℚ`-`Tendsto` Equivalence Bridge** — proves for ANY sequence
   `w : ℕ → ℕ` that `Tendsto (fun k => (w (k + 1) : ℚ) / (w k : ℚ)) atTop atTop` holds if and
   only if `∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < w k ∧ M * w k ≤ w (k + 1)`.
2. `H2`: **Pure-`ℕ` Van der Waerden Ratio-Growth Core** —
   `∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < Erdos138.W k ∧ M * Erdos138.W k ≤ Erdos138.W (k + 1)`.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R3

open Filter

/-- Exact equivalence between `Tendsto (w (k+1) / w k : ℚ) atTop atTop` and pure-`ℕ` eventual
positivity + multiplicative growth `M * w k ≤ w (k + 1)`. -/
def H1 : Prop :=
  ∀ w : ℕ → ℕ,
    atTop.Tendsto (fun k : ℕ => ((w (k + 1) : ℚ) / (w k : ℚ))) atTop ↔
      ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < w k ∧ M * w k ≤ w (k + 1)

/-- Pure-`ℕ` Van der Waerden ratio-growth core: for every `M : ℕ`, eventually `0 < W k` and
`M * W k ≤ W (k + 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < Erdos138.W k ∧ M * Erdos138.W k ≤ Erdos138.W (k + 1)

theorem main : H1 → H2 → type_of% @Erdos138.erdos_138.variants.quotient := by
  intro h1 h2
  exact (h1 Erdos138.W).mpr h2

end OMA.R_Erdos138_erdos_138_variants_quotient_R3
