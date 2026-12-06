import FormalConjectures.ErdosProblems.«126»

-- Reduction Erdos126.erdos_126.variants.isLittleO.R3 of Erdős Problem 126 (o(n / log n) variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Explicit Pairwise-Sum Witness Reduction of Erdős Problem 126 (`isLittleO` Variant)

Eliminates `Erdos126.IsMaximalAddFactorsCard`, the giant product `∏ p ∈ A.offDiag, (p.1 + p.2)`,
`A.offDiag`, and `=o[atTop]` from `Erdos126.erdos_126.variants.isLittleO`:
1. `H1`: **Unordered-Pair `biUnion` Identity & Witness Bridge** —
   (a) For every `A : Finset ℕ`, `(∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors` equals the union of
       `(p.1 + p.2).primeFactors` over ordered pairs `p ∈ A ×ˢ A` with `p.1 < p.2`.
   (b) If for every `ε > 0`, eventually every `n` admits an `n`-element witness `A : Finset ℕ` whose
       unordered pairwise-sum prime-factor count is `≤ ε * n / log n`, then every `f` satisfying
       `IsMaximalAddFactorsCard f` obeys `f(n) = o(n / log n)`.
2. `H2`: **Explicit Small-Prime-Support Witness Core** — existence of such `n`-element sets `A`
   for every `ε > 0` and all sufficiently large `n`.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R3

open Filter Finset
open scoped Asymptotics

/-- Unordered pairwise-sum prime-factor identity plus witness-to-`isLittleO` bridge. -/
def H1 : Prop :=
  (∀ A : Finset ℕ,
    (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors =
      ((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion (fun p => (p.1 + p.2).primeFactors)) ∧
  (∀ f : ℕ → ℕ, Erdos126.IsMaximalAddFactorsCard f →
    (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset ℕ, A.card = n ∧
      ((((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion
        (fun p => (p.1 + p.2).primeFactors)).card : ℝ) ≤ ε * (n : ℝ) / Real.log (n : ℝ)) →
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)))

/-- Explicit witness core: constructing `n`-element sets `A` whose pairwise sums have `o(n / log n)`
distinct prime factors. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset ℕ, A.card = n ∧
    ((((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion
      (fun p => (p.1 + p.2).primeFactors)).card : ℝ) ≤ ε * (n : ℝ) / Real.log (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos126.erdos_126.variants.isLittleO := by
  rintro ⟨_, hbridge⟩ hcore f hf
  exact hbridge f hf hcore

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R3
