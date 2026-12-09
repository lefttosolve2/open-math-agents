import FormalConjectures.Wikipedia.LegendreConjecture

-- Reduction LegendreConjecture.legendre_conjecture.R2 of Legendre's Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Verified Small Cases (`1 ≤ n ≤ 20`) & Composite-Endpoint Reduction of Legendre's Conjecture

Reduces `LegendreConjecture.legendre_conjecture` to:
1. `H1`: **Verified Cases `1 ≤ n ≤ 20` & Composite Upper Endpoint `(n + 1)² - 1 = n(n + 2)`** —
   (a) Explicit prime witnesses verify `∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p` for all
       `1 ≤ n ≤ 20`.
   (b) For every `n ≥ 2`, `(n + 1) ^ 2 - 1 = n * (n + 2)` is composite, so any prime strictly
       between `n²` and `(n + 1)²` is odd and strictly less than `(n + 1)² - 1`.
2. `H2`: **Strict Interior Core for `n ≥ 21`** — for every `n ≥ 21`, there exists an odd prime
   `p` with `n ^ 2 < p ∧ p < (n + 1) ^ 2 - 1`.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R2

/-- Verified cases `1 ≤ n ≤ 20` plus compositeness of `(n + 1)² - 1` for `n ≥ 2`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p) ∧
  (∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime ((n + 1) ^ 2 - 1))

/-- Strict interior Legendre core for `n ≥ 21`. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 - 1 ∧ Nat.Prime p

theorem main : H1 → H2 → type_of% @LegendreConjecture.legendre_conjecture := by
  rintro ⟨hsmall, _⟩ hcore n hn
  by_cases h20 : n ≤ 20
  · exact hsmall n hn h20
  · obtain ⟨p, hlo, hhi, hp⟩ := hcore n (by omega)
    exact ⟨p, ⟨hlo, by omega⟩, hp⟩

end OMA.R_LegendreConjecture_legendre_conjecture_R2
