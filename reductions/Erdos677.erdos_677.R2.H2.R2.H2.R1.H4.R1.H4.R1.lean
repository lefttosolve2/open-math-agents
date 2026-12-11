import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H4.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H4
-- Splits the above-k^3.1 regime (2^4096 <= k, k^31 < m^10) by the 2.829 Chebyshev ratio bound and m <= k^4:
--   H1: large ratio 2829 * (n + k) <= 1000 * (m + k) [closed by MultiScale ratio_bound_2829]
--   H2: quartic strip k^31 < m^10, m <= k^4, ratio < 2.829
--   H3: super-quartic frontier k^4 < m, ratio < 2.829

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H4_R1

/-- Large-ratio branch `2829 * (n + k) <= 1000 * (m + k)` above `k ^ 3.1` (closed by pure-Nat Chebyshev bound). -/
def H1 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m → k ^ 31 < m ^ 10 →
    2829 * (n + k) ≤ 1000 * (m + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quartic strip `k ^ 31 < m ^ 10`, `m <= k ^ 4` under `1000 * (m + k) < 2829 * (n + k)`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m → k ^ 31 < m ^ 10 → m ≤ k ^ 4 →
    1000 * (m + k) < 2829 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Super-quartic frontier `k ^ 4 < m` under `1000 * (m + k) < 2829 * (n + k)`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m → k ^ 4 < m →
    1000 * (m + k) < 2829 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 m n k hk4096 hsep hgt31
  by_cases hrat : 1000 * (m + k) < 2829 * (n + k)
  · by_cases hm4 : m ≤ k ^ 4
    · exact h2 m n k hk4096 hsep hgt31 hm4 hrat
    · exact h3 m n k hk4096 hsep (Nat.lt_of_not_ge hm4) hrat
  · exact h1 m n k hk4096 hsep hgt31 (Nat.le_of_not_lt hrat)

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H4_R1
