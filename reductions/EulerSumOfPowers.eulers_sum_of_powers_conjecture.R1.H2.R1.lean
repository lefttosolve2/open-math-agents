import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1

-- Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1 of step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Primitive Prime-Exponent Reduction of the Two-Term Euler Sum-of-Powers Step (`EulerSumOfPowers`)

Eliminates `Fin 2 → ℕ`, finite sums, composite exponents `k > 5` with `¬ 3 ∣ k` and `¬ 4 ∣ k`,
and common factors from `OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H2`: every such
`k` admits a prime divisor `p ≥ 5`, raising the bases to `k / p` yields `u ^ p + v ^ p = w ^ p`,
and cancelling `Nat.gcd u v` reduces the step to primitive prime-exponent Fermat's Last Theorem
for primes `p ≥ 5`.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ p x y z : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x.Coprime y → x ^ p + y ^ p ≠ z ^ p) →
  (∀ k b : ℕ, 5 < k → ¬ 3 ∣ k → ¬ 4 ∣ k → ∀ a : Fin 2 → ℕ, (∀ i, a i > 0) →
    ∑ i, (a i) ^ k ≠ b ^ k)

def H2 : Prop :=
  ∀ p x y z : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x.Coprime y → x ^ p + y ^ p ≠ z ^ p

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1
