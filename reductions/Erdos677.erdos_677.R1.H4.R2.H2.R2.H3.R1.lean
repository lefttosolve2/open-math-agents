import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R2.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H3`):

Splits the far-separated dyadic-cell regime (`2 ≤ e`, `5 ≤ k`, `k < 2 ^ (e + 1)`,
`n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1)`) into four disjoint subgoals:
1. `H1`: finite `e = 2` distance-3 leaf (`5 ≤ k ≤ 7`, `n < 2048`, `m / 8 = n / 8 + 3`).
2. `H2`: large-`n` `e = 2` distance-3 regime (`5 ≤ k ≤ 7`, `2048 ≤ n`, `m / 8 = n / 8 + 3`).
3. `H3`: `e = 2` distance-at-least-4 regime (`5 ≤ k ≤ 7`, `n / 8 + 4 ≤ m / 8`).
4. `H4`: higher-exponent far-separated regime (`3 ≤ e`, `5 ≤ k`, `k < 2 ^ (e + 1)`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1

/-- Finite `e = 2` distance-3 leaf (`5 ≤ k ≤ 7`, `n < 2048`, `m / 8 = n / 8 + 3`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → n < 2048 → n + k + 17 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 3 →
    (m + k) / 8 = n / 8 + 3 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 2` distance-3 regime (`5 ≤ k ≤ 7`, `2048 ≤ n`, `m / 8 = n / 8 + 3`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 2048 ≤ n → n + k + 17 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 3 →
    (m + k) / 8 = n / 8 + 3 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- `e = 2` distance-at-least-4 regime (`5 ≤ k ≤ 7`, `n / 8 + 4 ≤ m / 8`). -/
def H3 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → n + k + 25 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    n / 8 + 4 ≤ m / 8 →
    (m + k) / 8 = m / 8 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Higher-exponent far-separated dyadic-cell regime (`3 ≤ e`, `n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1)`). -/
def H4 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 3 ≤ e → n + k + 2 * 2 ^ (e + 1) + 1 ≤ m →
    k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1) →
    (m + k) / 2 ^ (e + 1) = m / 2 ^ (e + 1) →
    3 * 2 ^ (e + 1) - k + 1 ≤ m - n →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H3
  try dsimp only
  intro n m k e hk he2 hgap hkB hnq hmq hndiv hmge3 hmkdiv hlo
  rcases (show e = 2 ∨ 3 ≤ e by omega) with rfl | he3
  · have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have h23 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
    rw [h22] at hnq hmq
    rw [h23] at hgap hkB hndiv hmge3 hmkdiv
    have hk7 : k ≤ 7 := by omega
    rcases (show m / 8 = n / 8 + 3 ∨ n / 8 + 4 ≤ m / 8 by omega) with hm3 | hm4
    · have hgap17 : n + k + 17 ≤ m := by omega
      have hmk3 : (m + k) / 8 = n / 8 + 3 := by omega
      rcases lt_or_ge n 2048 with hn_lt | hn_ge
      · exact h1 n m k hk hk7 hn_lt hgap17 hnq hmq hndiv hm3 hmk3
      · exact h2 n m k hk hk7 hn_ge hgap17 hnq hmq hndiv hm3 hmk3
    · have hgap25 : n + k + 25 ≤ m := by omega
      exact h3 n m k hk hk7 hgap25 hnq hmq hndiv hm4 hmkdiv
  · exact h4 n m k e hk he3 hgap hkB hnq hmq hndiv hmge3 hmkdiv hlo

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1
