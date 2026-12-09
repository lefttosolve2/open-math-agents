import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R2.H1.R1.H2.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H1.R1.H2.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1.H3`):

Splits the large-`n` `e = 2` distance-2 minimal-cell tail (`5 ≤ k ≤ 7`,
`6144 ≤ n`, `m / 8 = n / 8 + 2`) into three disjoint `n`-range subgoals:
1. `H1`: finite band `6144 ≤ n < 8192` (`768 ≤ n / 8 < 1024`, closed by `decide +kernel`).
2. `H2`: finite band `8192 ≤ n < 10240` (`1024 ≤ n / 8 < 1280`, closed by `decide +kernel`).
3. `H3`: asymptotic tail `10240 ≤ n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1_H3_R1

/-- Finite `e = 2` distance-2 minimal-cell leaf (`5 ≤ k ≤ 7`, `6144 ≤ n < 8192`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 6144 ≤ n → n < 8192 → n + k + 9 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 2 →
    (m + k) / 8 = n / 8 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Finite `e = 2` distance-2 minimal-cell leaf (`5 ≤ k ≤ 7`, `8192 ≤ n < 10240`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 8192 ≤ n → n < 10240 → n + k + 9 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 2 →
    (m + k) / 8 = n / 8 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 2` distance-2 minimal-cell tail (`5 ≤ k ≤ 7`, `10240 ≤ n`). -/
def H3 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 10240 ≤ n → n + k + 9 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 2 →
    (m + k) / 8 = n / 8 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1.H3
  try dsimp only
  intro n m k hk5 hk7 hn6144 hgap hn4 hm4 hn8 hm8 hmk8
  rcases lt_or_ge n 8192 with hn_lt8 | hn_ge8
  · exact h1 n m k hk5 hk7 hn6144 hn_lt8 hgap hn4 hm4 hn8 hm8 hmk8
  · rcases lt_or_ge n 10240 with hn_lt10 | hn_ge10
    · exact h2 n m k hk5 hk7 hn_ge8 hn_lt10 hgap hn4 hm4 hn8 hm8 hmk8
    · exact h3 n m k hk5 hk7 hn_ge10 hgap hn4 hm4 hn8 hm8 hmk8

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1_H2_R1_H3_R1
