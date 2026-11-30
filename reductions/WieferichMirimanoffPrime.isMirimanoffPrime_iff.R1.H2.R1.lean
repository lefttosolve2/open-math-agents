import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1

-- Reduction WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R1 of step WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2
-- Credit: @Oceanswave

/-!
# Halved-Exponent Coprime-Splitting Reduction for Mirimanoff Primes (`WieferichMirimanoffPrime`)

Unfolds `IsMirimanoffPrime p` (`p.Prime ∧ p ^ 2 ∣ 3 ^ (p - 1) - 1`) and factors
`3 ^ (p - 1) - 1 = (3 ^ ((p - 1) / 2) - 1) * (3 ^ ((p - 1) / 2) + 1)` for odd primes
`p ≥ 970000000000000`: since the two factors differ by `2` and `p > 2`, `p` divides at most one
factor, halving the exponent in `OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1.H2`.
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1

def H1 : Prop :=
  (∀ p : ℕ, 970000000000000 ≤ p → p.Prime →
    ¬ p ^ 2 ∣ 3 ^ ((p - 1) / 2) - 1 ∧ ¬ p ^ 2 ∣ 3 ^ ((p - 1) / 2) + 1) →
  (∀ p : ℕ, 970000000000000 ≤ p → ¬ IsMirimanoffPrime p)

def H2 : Prop :=
  ∀ p : ℕ, 970000000000000 ≤ p → p.Prime →
    ¬ p ^ 2 ∣ 3 ^ ((p - 1) / 2) - 1 ∧ ¬ p ^ 2 ∣ 3 ^ ((p - 1) / 2) + 1

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1
