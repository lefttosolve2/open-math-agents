import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H2
-- Splits the moderate-k linear corridor (29 <= k < 2^512, m < 324 * k) into four sub-regimes:
--   H1: 29 <= k < 131072, m < 324 * k
--   H2: 131072 <= k < 350942051774630297520, m < 324 * k
--   H3: 350942051774630297520 <= k < 2^512, m < 7 * k [closed by linear_substrip_1]
--   H4: 350942051774630297520 <= k < 2^512, 7 * k <= m < 324 * k

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H2_R1

/-- Medium-`k` linear regime `29 <= k < 131072`, `m < 324 * k`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k < 131072 → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Intermediate-`k` linear regime `131072 <= k < 350942051774630297520`, `m < 324 * k`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 131072 ≤ k → k < 350942051774630297520 → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Linear sub-strip `m < 7 * k` for `350942051774630297520 <= k < 2 ^ 512` (closed by Chebyshev prime-in-interval). -/
def H3 : Prop :=
  ∀ m n k : ℕ, 350942051774630297520 ≤ k → k < 2 ^ 512 → n + k ≤ m → m < 7 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper linear sub-strip `7 * k <= m < 324 * k` for `350942051774630297520 <= k < 2 ^ 512`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 350942051774630297520 ≤ k → k < 2 ^ 512 → n + k ≤ m → 7 * k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 m n k hk29 hk512 hsep hm324
  by_cases hk17 : k < 131072
  · exact h1 m n k hk29 hk17 hsep hm324
  · by_cases hkL : k < 350942051774630297520
    · exact h2 m n k (Nat.le_of_not_lt hk17) hkL hsep hm324
    · by_cases hm7 : m < 7 * k
      · exact h3 m n k (Nat.le_of_not_lt hkL) hk512 hsep hm7
      · exact h4 m n k (Nat.le_of_not_lt hkL) hk512 hsep (Nat.le_of_not_lt hm7) hm324

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H2_R1
