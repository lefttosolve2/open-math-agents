import OMAReductions.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1
import Mathlib

-- Sub-reduction RegularPrimes.isRegularPrime_iff_Bernoulli.R1.H2.R1 of H2 of reduction
-- RegularPrimes.isRegularPrime_iff_Bernoulli.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving both closes H2.
--
-- H2 of R1 is the "Bernoulli divisibility obstructs regularity" half of Kummer's criterion:
-- if `p` divides none of the numerators of `B 2, B 4, …, B (p-3)`, then `p` is regular.
--
-- The split is by `p = 2` versus `p` odd, and it is a real distinction rather than a bookkeeping one:
-- at `p = 2` the index range `Icc 2 (p - 3) = Icc 2 0` is **empty**, so the hypothesis is vacuous and the
-- claim reduces to the trivial regularity of 2; for odd `p` the range is nonempty and the full Kummer
-- construction (unramified cyclic extension, reflection theorem) is required.  A proof of the odd case
-- therefore says nothing about the even one, and vice versa.

namespace OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1_H2_R1

open scoped NumberField

/-- The degenerate case `p = 2`, where the divisibility hypothesis is vacuous. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p = 2 →
    (∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) →
    RegularPrimes.IsRegularPrime p

/-- The substantive case: odd `p`, where the index range is nonempty. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) →
    RegularPrimes.IsRegularPrime p

theorem main : H1 → H2 → OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1.H2 := by
  intro h1 h2 p hp hhyp
  by_cases h2p : p = 2
  · exact h1 p h2p hhyp
  · exact h2 p h2p hhyp

end OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1_H2_R1
