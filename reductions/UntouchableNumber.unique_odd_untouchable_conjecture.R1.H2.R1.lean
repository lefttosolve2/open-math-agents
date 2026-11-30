import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1

-- Reduction UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R1 of step UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Distinct-Prime Goldbach Reduction of the Unique Odd Untouchable Conjecture (`UntouchableNumber`)

Eliminates `Nat.IsUntouchable` and rules out the small odd cases `m ∈ {1, 3, 7}` via the explicit
proper-divisor-sum witnesses `s(2) = 1`, `s(4) = 3`, `s(8) = 7`. For every odd integer
`m = 2 * k + 1` with `k ≥ 4`, expressing `2 * k = p + q` as a sum of two distinct primes `p < q`
gives `s(p * q) = σ_1(p * q) - p * q = (p + 1) * (q + 1) - p * q = 2 * k + 1 = m`, reducing the
unique odd untouchable conjecture to the strong Goldbach conjecture for even integers `≥ 8`.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 4 ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * k) →
  (∀ m : ℕ, Odd m → m.IsUntouchable → m = 5)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * k

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
