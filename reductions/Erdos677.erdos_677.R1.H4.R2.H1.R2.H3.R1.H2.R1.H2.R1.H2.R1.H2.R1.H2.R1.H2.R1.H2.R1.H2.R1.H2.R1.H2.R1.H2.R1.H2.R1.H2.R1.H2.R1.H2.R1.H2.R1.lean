import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2`):

Splits the `e = 3`, `5 ≤ k ≤ 7`, `16384 ≤ n` super-minimal adjacent 16-cell regime
(`n / 8 < (n + k) / 8`, `m / 8 < (m + k) / 8`, `n / 16 = (n + k) / 16`,
`m / 16 = n / 16 + 1`, `(m + k) / 16 = n / 16 + 1`)
into two disjoint subgoals:
1. `H1`: finite leaf band `16384 ≤ n < 17408` (`1024 ≤ n / 16 < 1088`).
2. `H2`: large-`n` tail `17408 ≤ n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Finite `e = 3` super-minimal adjacent-cell band (`5 ≤ k ≤ 7`, `16384 ≤ n < 17408`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 16384 ≤ n → n < 17408 → n + k ≤ m →
    n / 8 < (n + k) / 8 → m / 8 < (m + k) / 8 →
    n / 16 = (n + k) / 16 →
    m / 16 = n / 16 + 1 →
    (m + k) / 16 = n / 16 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 3` super-minimal adjacent-cell tail (`5 ≤ k ≤ 7`, `17408 ≤ n`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 17408 ≤ n → n + k ≤ m →
    n / 8 < (n + k) / 8 → m / 8 < (m + k) / 8 →
    n / 16 = (n + k) / 16 →
    m / 16 = n / 16 + 1 →
    (m + k) / 16 = n / 16 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  try dsimp only
  intro n m k hk5 hk7 hn16384 hnm hn8 hm8 hn16 hm16 hmk16
  rcases lt_or_ge n 17408 with hn_lt17 | hn_ge17
  · exact h1 n m k hk5 hk7 hn16384 hn_lt17 hnm hn8 hm8 hn16 hm16 hmk16
  · exact h2 n m k hk5 hk7 hn_ge17 hnm hn8 hm8 hn16 hm16 hmk16

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
