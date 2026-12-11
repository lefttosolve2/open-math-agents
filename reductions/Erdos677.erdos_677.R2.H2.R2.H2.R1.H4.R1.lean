import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
import Mathlib.Data.Nat.Log
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H4
-- Splits the high-m Wall 2 regime (29 <= k, 324 * k <= m) into four regimes:
--   H1: 29 <= k < 2^4096, 324 * k <= m
--   H2: 2^4096 <= k, 324 * k <= m, 50 * m <= k^2 * (Nat.log 2 k)^2 [closed by QuadraticClosure]
--   H3: 2^4096 <= k, k^2 * (Nat.log 2 k)^2 <= 50 * m, m^10 <= k^31 [reduced to CubicClosure]
--   H4: 2^4096 <= k, k^31 < m^10

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1

/-- High-`m` regime for `29 <= k < 2 ^ 4096`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k < 2 ^ 4096 → n + k ≤ m → 324 * k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quadratic-log strip `324 * k <= m`, `50 * m <= k ^ 2 * (Nat.log 2 k) ^ 2` for `2 ^ 4096 <= k` (closed). -/
def H2 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m → 324 * k ≤ m →
    50 * m ≤ k ^ 2 * (Nat.log 2 k) ^ 2 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Supercubic strip `k ^ 2 * (Nat.log 2 k) ^ 2 <= 50 * m`, `m ^ 10 <= k ^ 31` for `2 ^ 4096 <= k`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m →
    k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m → m ^ 10 ≤ k ^ 31 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Above-`k ^ 3.1` regime `k ^ 31 < m ^ 10` for `2 ^ 4096 <= k`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → n + k ≤ m → k ^ 31 < m ^ 10 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 m n k hk29 hsep hm324
  by_cases hk4096 : k < 2 ^ 4096
  · exact h1 m n k hk29 hk4096 hsep hm324
  · have hk_ge : 2 ^ 4096 ≤ k := Nat.le_of_not_lt hk4096
    by_cases hquad : 50 * m ≤ k ^ 2 * (Nat.log 2 k) ^ 2
    · exact h2 m n k hk_ge hsep hm324 hquad
    · have hlo : k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m := Nat.le_of_lt (Nat.lt_of_not_ge hquad)
      by_cases hcub : m ^ 10 ≤ k ^ 31
      · exact h3 m n k hk_ge hsep hlo hcub
      · exact h4 m n k hk_ge hsep (Nat.lt_of_not_ge hcub)

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
