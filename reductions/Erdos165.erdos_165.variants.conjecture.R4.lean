import FormalConjectures.ErdosProblems.«165»

-- Reduction Erdos165.erdos_165.variants.conjecture.R4 of Erdős Problem 165 (`R(3, k) ~ k² / (2 log k)`)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two-Sided `ε`-Band Asymptotic Split of Erdős Problem 165 (`R(3, k) ~ k² / (2 log k)`)

Splits the Campos–Jenssen–Michelen–Sahasrabudhe / Hefty–Horn–King–Pfender conjecture
`R(3, k) ~ k² / (2 log k)` into its exact two-sided asymptotic components:

1. `H1`: **Exact `ε`-Band to `IsEquivalent` (`~[atTop]`) Bridge** — for any `f : ℕ → ℕ`,
   `f(k) ~ k² / (2 log k)` holds if and only if for every `ε > 0`, eventually
   `(1 / 2 - ε) * k² / log k ≤ f(k) ≤ (1 / 2 + ε) * k² / log k`.
2. `H2`: **Lower Bound (`(1 / 2 - ε) k² / log k ≤ R(3, k)`)** — the Hefty–Horn–King–Pfender
   asymptotic lower bound (sibling `erdos_165.variants.lower`).
3. `H3`: **Upper Bound (`R(3, k) ≤ (1 / 2 + ε) k² / log k`)** — the open upper half improving
   Shearer's constant `1` down to `1 / 2`.
-/

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R4

open Filter Real
open scoped Asymptotics

/-- Exact equivalence between `f(k) ~ k² / (2 log k)` and two-sided `(1 / 2 ± ε) k² / log k`
asymptotic bounds. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ,
    ((∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (f k : ℝ)) ∧
     (∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        (f k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log k)) ↔
    ((fun k : ℕ => (f k : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2 / (2 * Real.log k)))

/-- Lower bound half: `(1 / 2 - ε) k² / log k ≤ R(3, k)` eventually for every `ε > 0`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (SimpleGraph.classicalRamsey 3 k : ℝ)

/-- Open upper bound half: `R(3, k) ≤ (1 / 2 + ε) k² / log k` eventually for every `ε > 0`. -/
def H3 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (SimpleGraph.classicalRamsey 3 k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log k

theorem main : H1 → H2 → H3 → type_of% @Erdos165.erdos_165.variants.conjecture := by
  intro h1 h2 h3
  exact (h1 (SimpleGraph.classicalRamsey 3)).mp ⟨h2, h3⟩

end OMA.R_Erdos165_erdos_165_variants_conjecture_R4
