import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1 of step Erdos677.erdos_677.R2.H2.R2.H2
-- Partitions the k >= 5 smooth collision regime into four disjoint (k, m) zones:
--   H1: small k (5 <= k <= 28)
--   H2: linear corridor, moderate k (29 <= k < 2^512, m < 324 * k)
--   H3: linear corridor, large k (2^512 <= k, m < 324 * k) [closed by LinearBridge]
--   H4: high-m Wall 2 regime (29 <= k, 324 * k <= m)

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1

/-- Small window lengths `5 <= k <= 28`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Linear regime `m < 324 * k` for `29 <= k < 2 ^ 512`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k < 2 ^ 512 → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Linear regime `m < 324 * k` for `2 ^ 512 <= k` (closed by linear bridge). -/
def H3 : Prop :=
  ∀ m n k : ℕ, 2 ^ 512 ≤ k → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- High-`m` Wall 2 regime `324 * k <= m` for `29 <= k`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4 m n k hk5 hsep _hsmooth
  by_cases hk28 : k ≤ 28
  · exact h1 m n k hk5 hk28 hsep
  · have hk29 : 29 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hk28)
    by_cases hm324 : m < 324 * k
    · by_cases hk512 : k < 2 ^ 512
      · exact h2 m n k hk29 hk512 hsep hm324
      · exact h3 m n k (Nat.le_of_not_lt hk512) hsep hm324
    · exact h4 m n k hk29 hsep (Nat.le_of_not_lt hm324)

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
