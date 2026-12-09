import Mathlib

/-!
# Euclid's theorem by sieving over a primorial period
Source: https://mathoverflow.net/questions/168204
The asker gives a proof of the infinitude of primes: for a finite set `S` of primes with product `P`,
every interval of length `P` contains exactly `∏ (p - 1)` integers coprime to `P` (the sifting function
is `P`-periodic and takes the value `P ∏ (1 - 1/p)`), and this number is at least one.
The claim below states this counting identity (for every interval of length `m * P`, with `m * ∏ (p - 1)`
integers coprime to `P`) and the resulting Euclid conclusion that some prime lies outside `S`.
-/

namespace OMA.S_mo_168204

theorem main : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
    (∀ a m : ℕ, ((Finset.Ico a (a + m * ∏ p ∈ S, p)).filter
        (fun n => Nat.Coprime n (∏ p ∈ S, p))).card = m * ∏ p ∈ S, (p - 1)) ∧
    ∃ q : ℕ, q.Prime ∧ q ∉ S := by
  sorry

end OMA.S_mo_168204
