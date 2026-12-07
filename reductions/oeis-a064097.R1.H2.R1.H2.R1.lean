import OMAReductions.R_oeis_a064097_R1_H2_R1
import Mathlib

-- Reduction oeis-a064097.R1.H2.R1.H2.R1 of step oeis-a064097.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
# A064097: the constant-reserve split of the rough-prime core

Step `oeis-a064097.R1.H2.R1.H2` asks: for a prime `p` with no divisor `2*q`
(`q` prime, `q <= 2000000`) of `p-1`, show `a p < 5/2 * log p`.

For odd such `p` the excluded `q = 2` forces `p - 1 = 2*m` with `m` odd, and
each excluded `q` transfers from `p-1` to `m`. Then `a p = 2 + a m` and
`log p > log (2*m)`, so the target follows from the single reserve statement
`a m + (2 - 5/2*log 2) <= 5/2 * log m`, which is one log-step stronger than
the target at `m`; the constant `2 - 5/2*log 2` is exactly the deficit of the
safe-prime step `m -> 2*m+1`. The small primes `p = 2, 3` are the second
hypothesis, keeping `main` free of numeric log estimates.
-/

namespace OMA.R_oeis_a064097_R1_H2_R1_H2_R1

open Real

/-- The reserve statement: every odd `2*10^6`-rough `m > 1` already satisfies
the target bound with the constant reserve `2 - 5/2*log 2` to spare. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
  ∀ m : ℕ, 1 < m → Odd m → (∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ q ∣ m) →
    (a m : ℝ) + (2 - (5/2 : ℝ) * log 2) ≤ (5/2 : ℝ) * log (m : ℝ)

/-- The target bound at the small primes, where the rough-prime hypothesis is
not needed. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
  ∀ p : ℕ, p.Prime → p ≤ 3 → (a p : ℝ) < (5/2 : ℝ) * log (p : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a064097_R1_H2_R1.H2 := by
  intro h1 h2 a hone hprime hmul p hp hrough
  by_cases hsmall : p ≤ 3
  · exact h2 a hone hprime hmul p hp hsmall
  push_neg at hsmall
  have hpne : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hpne
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k + 1 := hodd
  have hp1 : p - 1 = 2*k := by omega
  have h4 : ¬ (4 ∣ p - 1) := by
    intro h
    exact (hrough 2 Nat.prime_two (by norm_num)) h
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      obtain ⟨j, hj⟩ := he
      exact h4 ⟨j, by omega⟩
    · exact ho
  have hk1 : 1 < k := by omega
  have hkrough : ∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ q ∣ k := by
    intro q hq hle hqk
    obtain ⟨t, ht⟩ := hqk
    exact (hrough q hq hle) ⟨t, by rw [hp1, ht]; ring⟩
  have ha2 : a 2 = 1 := by
    have h := hprime 2 Nat.prime_two
    simpa [hone] using h
  have hap : a p = 2 + a k := by
    rw [hprime p hp, hp1, hmul 2 k (by norm_num) hk1, ha2]
    omega
  have hkbound := h1 a hone hprime hmul k hk1 hkodd hkrough
  have hlog2k : log ((2*k : ℕ) : ℝ) = log 2 + log (k : ℝ) := by
    rw [Nat.cast_mul, log_mul (by norm_num) (by positivity)]
    norm_num
  have hlt : log ((2*k : ℕ) : ℝ) < log (p : ℝ) := by
    apply log_lt_log
    · positivity
    · exact_mod_cast (by omega : 2*k < p)
  calc (a p : ℝ) = 2 + (a k : ℝ) := by rw [hap]; push_cast; ring
    _ ≤ (5/2 : ℝ) * log (k : ℝ) + (5/2 : ℝ) * log 2 := by linarith
    _ = (5/2 : ℝ) * log ((2*k : ℕ) : ℝ) := by rw [hlog2k]; ring
    _ < (5/2 : ℝ) * log (p : ℝ) := by
        exact mul_lt_mul_of_pos_left hlt (by norm_num)

end OMA.R_oeis_a064097_R1_H2_R1_H2_R1
