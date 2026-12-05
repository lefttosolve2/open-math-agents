import FormalConjectures.ErdosProblems.«470»
import Mathlib

/-!
# General deficient-base core-gap reduction for Erdős Problem 470 — ii

Generalizes `R1`, `R2`, and `R3` (which restrict to two-prime products `2^k * p * q`) to
arbitrary coprime products `m * t` of a deficient base `m` and a coprime multiplier `t` whose
prime factors all exceed the excess `E = σ(m) * σ(t) - 2 * m * t`. This subsumes the
Amato–Hasler–Melfi–Parton multi-prime primitive weird number constructions (arbitrary number of
odd prime factors) as well as multi-prime extensions `t = p₁ * ... * pₛ`.

* `H1`: General core-gap primitive weird criterion: if `m * t` has positive excess `E`, every
  prime factor of `t` exceeds `E`, `E` is not a subset sum of divisors of `m`, and every maximal
  proper divisor `(m * t) / r` is non-abundant, then `m * t` is primitive weird.
* `H2`: Existence of arbitrarily large triples `(m, t, E)` meeting these pure divisor-sum
  conditions (with no mention of `Weird`, `Pseudoperfect`, or `PrimitiveWeird`).
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R4

open Finset

/-- General core-gap primitive weird criterion for arbitrary coprime products `m * t`. -/
def H1 : Prop :=
  ∀ m t E : ℕ, 0 < m → 0 < t → Nat.Coprime m t → 0 < E →
    (∑ d ∈ m.divisors, d) * (∑ d ∈ t.divisors, d) = 2 * m * t + E →
    (∀ p ∈ t.primeFactors, E < p) →
    (∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E) →
    (∀ r ∈ (m * t).primeFactors, ∑ d ∈ ((m * t) / r).divisors, d ≤ 2 * ((m * t) / r)) →
    Erdos470.PrimitiveWeird (m * t)

/-- Existence of arbitrarily large arithmetic triples `(m, t, E)` satisfying the criterion. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ m t E : ℕ, B < m * t ∧ 0 < m ∧ 0 < t ∧ Nat.Coprime m t ∧ 0 < E ∧
    (∑ d ∈ m.divisors, d) * (∑ d ∈ t.divisors, d) = 2 * m * t + E ∧
    (∀ p ∈ t.primeFactors, E < p) ∧
    (∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E) ∧
    (∀ r ∈ (m * t).primeFactors, ∑ d ∈ ((m * t) / r).divisors, d ≤ 2 * ((m * t) / r))

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.ii := by
  intro h1 h2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨m, t, E, hgt, hm, ht, hcop, hE, hbal, hprimes, hgap, hmax⟩ := h2 B
  have hpw : Erdos470.PrimitiveWeird (m * t) := h1 m t E hm ht hcop hE hbal hprimes hgap hmax
  have hle : m * t ≤ B := hB hpw
  omega

end OMA.R_Erdos470_erdos_470_parts_ii_R4
