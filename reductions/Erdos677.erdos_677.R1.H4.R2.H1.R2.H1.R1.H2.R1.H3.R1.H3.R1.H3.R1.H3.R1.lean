import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H1.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3`):

Splits the `e = 2`, `5 ≤ k ≤ 7`, `18432 ≤ n` adjacent 8-cell regime
(`m / 8 = n / 8 + 1`, `n / 8 = (n + k) / 8`, `(m + k) / 8 = n / 8 + 1`)
into three disjoint subgoals:
1. `H1`: finite leaf band `18432 ≤ n < 20480` (`2304 ≤ n / 8 < 2560`).
2. `H2`: finite leaf band `20480 ≤ n < 22528` (`2560 ≤ n / 8 < 2816`).
3. `H3`: large-`n` tail `22528 ≤ n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Finite `e = 2` minimal adjacent-cell band (`5 ≤ k ≤ 7`, `18432 ≤ n < 20480`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 18432 ≤ n → n < 20480 → n + k ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 1 →
    (m + k) / 8 = n / 8 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Finite `e = 2` minimal adjacent-cell band (`5 ≤ k ≤ 7`, `20480 ≤ n < 22528`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 20480 ≤ n → n < 22528 → n + k ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 1 →
    (m + k) / 8 = n / 8 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 2` minimal adjacent-cell tail (`5 ≤ k ≤ 7`, `22528 ≤ n`). -/
def H3 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 22528 ≤ n → n + k ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 1 →
    (m + k) / 8 = n / 8 + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3
  try dsimp only
  intro n m k hk5 hk7 hn18432 hnm hn4 hm4 hn8 hm8 hmk8
  rcases lt_or_ge n 20480 with hn_lt20 | hn_ge20
  · exact h1 n m k hk5 hk7 hn18432 hn_lt20 hnm hn4 hm4 hn8 hm8 hmk8
  · rcases lt_or_ge n 22528 with hn_lt22 | hn_ge22
    · exact h2 n m k hk5 hk7 hn_ge20 hn_lt22 hnm hn4 hm4 hn8 hm8 hmk8
    · exact h3 n m k hk5 hk7 hn_ge22 hnm hn4 hm4 hn8 hm8 hmk8

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
