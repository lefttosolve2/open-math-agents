import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H1.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H1
-- Splits the high-m regime 29 <= k < 2^4096 (324 * k <= m) at k = 2^2048 into:
--   H1: 29 <= k < 2^2048, 324 * k <= m
--   H2: 2^2048 <= k < 2^4096, k^2 * (Nat.log 2 k)^2 <= 50 * m, m^10 <= k^31 [closed by SuperCubicV2]
--   H3: 2^2048 <= k < 2^4096, 324 * k <= m, outside the super-cubic strip

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H1_R1

/-- High-`m` regime `324 * k <= m` for `29 <= k < 2 ^ 2048`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k < 2 ^ 2048 → n + k ≤ m → 324 * k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Super-cubic strip `k ^ 2 * (Nat.log 2 k) ^ 2 <= 50 * m`, `m ^ 10 <= k ^ 31` for `2 ^ 2048 <= k < 2 ^ 4096` (closed by SuperCubicV2). -/
def H2 : Prop :=
  ∀ m n k : ℕ, 2 ^ 2048 ≤ k → k < 2 ^ 4096 → n + k ≤ m →
    k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m → m ^ 10 ≤ k ^ 31 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining high-`m` bands for `2 ^ 2048 <= k < 2 ^ 4096` outside the super-cubic strip. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 2 ^ 2048 ≤ k → k < 2 ^ 4096 → n + k ≤ m → 324 * k ≤ m →
    (50 * m < k ^ 2 * (Nat.log 2 k) ^ 2 ∨ k ^ 31 < m ^ 10) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 m n k hk29 hk4096 hsep hm324
  by_cases hk2048 : k < 2 ^ 2048
  · exact h1 m n k hk29 hk2048 hsep hm324
  · have hk_ge : 2 ^ 2048 ≤ k := Nat.le_of_not_lt hk2048
    by_cases hlo : k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m
    · by_cases hhi : m ^ 10 ≤ k ^ 31
      · exact h2 m n k hk_ge hk4096 hsep hlo hhi
      · exact h3 m n k hk_ge hk4096 hsep hm324 (Or.inr (Nat.lt_of_not_ge hhi))
    · exact h3 m n k hk_ge hk4096 hsep hm324 (Or.inl (Nat.lt_of_not_ge hlo))

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H1_R1
