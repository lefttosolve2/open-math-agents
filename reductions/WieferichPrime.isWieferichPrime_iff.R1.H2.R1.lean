import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1

-- Reduction WieferichPrime.isWieferichPrime_iff.R1.H2.R1 of step WieferichPrime.isWieferichPrime_iff.R1.H2
-- Credit: @Oceanswave

/-!
# Halved-Exponent Coprime-Splitting Reduction for Wieferich Primes (`WieferichPrime`)

Unfolds `IsWieferichPrime p` (`p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1`) and factors
`2 ^ (p - 1) - 1 = (2 ^ ((p - 1) / 2) - 1) * (2 ^ ((p - 1) / 2) + 1)` for odd primes
`p ≥ 2 ^ 64`: since the two factors differ by `2` and `p > 2`, `p` divides at most one factor,
so `p ^ 2` must divide one of them, halving the exponent in `OMA.R_WieferichPrime_isWieferichPrime_iff_R1.H2`.
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1

def H1 : Prop :=
  (∀ p : ℕ, 2 ^ 64 ≤ p → p.Prime →
    ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) - 1 ∧ ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1) →
  (∀ p : ℕ, 2 ^ 64 ≤ p → ¬ IsWieferichPrime p)

def H2 : Prop :=
  ∀ p : ℕ, 2 ^ 64 ≤ p → p.Prime →
    ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) - 1 ∧ ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1
