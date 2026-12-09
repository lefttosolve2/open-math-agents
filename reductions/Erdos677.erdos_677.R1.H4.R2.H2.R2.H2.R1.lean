import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R2.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H2`):

Splits the distance-2 super-minimal dyadic-cell regime (`3 ≤ e`, `5 ≤ k`,
`2 * k < 2 ^ (e + 1)`, `m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`)
into four disjoint subgoals:
1. `H1`: finite `e = 3` leaf `5 ≤ k ≤ 7`, `n < 512` (`n / 16 < 32`, closed by `decide +kernel`).
2. `H2`: finite `e = 3` band `5 ≤ k ≤ 7`, `512 ≤ n < 1024` (`32 ≤ n / 16 < 64`).
3. `H3`: large-`n` `e = 3` regime `5 ≤ k ≤ 7`, `1024 ≤ n`.
4. `H4`: higher-exponent distance-2 super-minimal regime `4 ≤ e`, `5 ≤ k`, `2 * k < 2 ^ (e + 1)`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1

/-- Finite `e = 3` distance-2 super-minimal leaf (`5 ≤ k ≤ 7`, `n < 512`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → n < 512 → n + k + 17 ≤ m →
    n / 8 < (n + k) / 8 → m / 8 < (m + k) / 8 →
    n / 16 = (n + k) / 16 →
    m / 16 = n / 16 + 2 →
    (m + k) / 16 = n / 16 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Finite `e = 3` distance-2 super-minimal band (`5 ≤ k ≤ 7`, `512 ≤ n < 1024`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 512 ≤ n → n < 1024 → n + k + 17 ≤ m →
    n / 8 < (n + k) / 8 → m / 8 < (m + k) / 8 →
    n / 16 = (n + k) / 16 →
    m / 16 = n / 16 + 2 →
    (m + k) / 16 = n / 16 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 3` distance-2 super-minimal regime (`5 ≤ k ≤ 7`, `1024 ≤ n`). -/
def H3 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 1024 ≤ n → n + k + 17 ≤ m →
    n / 8 < (n + k) / 8 → m / 8 < (m + k) / 8 →
    n / 16 = (n + k) / 16 →
    m / 16 = n / 16 + 2 →
    (m + k) / 16 = n / 16 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Higher-exponent distance-2 super-minimal regime (`4 ≤ e`, `5 ≤ k`, `2 * k < 2 ^ (e + 1)`). -/
def H4 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 4 ≤ e → n + k + 2 ^ (e + 1) + 1 ≤ m →
    2 * k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    2 * 2 ^ (e + 1) - k + 1 ≤ m - n → m - n ≤ 2 * 2 ^ (e + 1) + k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H2
  try dsimp only
  intro n m k e hk he3 hgap h2kB hnq hmq hndiv hmdiv hmkdiv hlo hhi
  rcases (show e = 3 ∨ 4 ≤ e by omega) with rfl | he4
  · have h23 : (2 : ℕ) ^ 3 = 8 := by norm_num
    have h24 : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
    rw [h23] at hnq hmq
    rw [h24] at hgap h2kB hndiv hmdiv hmkdiv
    have hk7 : k ≤ 7 := by omega
    have hgap17 : n + k + 17 ≤ m := by omega
    rcases lt_or_ge n 512 with hn_lt512 | hn_ge512
    · exact h1 n m k hk hk7 hn_lt512 hgap17 hnq hmq hndiv hmdiv hmkdiv
    · rcases lt_or_ge n 1024 with hn_lt1024 | hn_ge1024
      · exact h2 n m k hk hk7 hn_ge512 hn_lt1024 hgap17 hnq hmq hndiv hmdiv hmkdiv
      · exact h3 n m k hk hk7 hn_ge1024 hgap17 hnq hmq hndiv hmdiv hmkdiv
  · exact h4 n m k e hk he4 hgap h2kB hnq hmq hndiv hmdiv hmkdiv hlo hhi

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1
