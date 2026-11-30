import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1

-- Reduction Erdos878.erdos_878.parts.vi.R1.H2.R1 of step Erdos878.erdos_878.parts.vi.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Triple-`Nat.log 3` & Cleared-Denominator Reduction of Erdős Problem 878(vi) (`R1.H2.R1`)

Reduces `OMA.R_Erdos878_erdos_878_parts_vi_R1.H2` completely out of `Erdos878.H`, `ℝ`, `/`,
`C : ℝ`, `Filter.atTop`, and all three nested `Real.log`s:
1. Unfolding `Erdos878.H (2 ^ k) = ∑ n ∈ Ico 1 (2 ^ k), (f n : ℝ) / n` and multiplying by
   `P = ∏ n ∈ Ico 1 (2 ^ k), n > 0` clears all denominators into `ℕ`.
2. Since `Real.exp 1 < 3`, iterating `Nat.log 3 m ≤ Real.log m` three times for `k ≥ 27` yields
   `Nat.log 3 (Nat.log 3 (Nat.log 3 k)) ≤ Real.log (Real.log (Real.log k))`, lifting the pure-`ℕ`
   bound losslessly back to `Erdos878.H (2 ^ k) ≤ C * 2 ^ k * log (log (log k))`.
-/

namespace OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    let I : Finset ℕ := Finset.Ico 1 (2 ^ k)
    let P : ℕ := ∏ n ∈ I, n
    ∑ n ∈ I, Erdos878.f n * (P / n) ≤
      C * 2 ^ k * Nat.log 3 (Nat.log 3 (Nat.log 3 k)) * P) →
  (
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))
  )

def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    let I : Finset ℕ := Finset.Ico 1 (2 ^ k)
    let P : ℕ := ∏ n ∈ I, n
    ∑ n ∈ I, Erdos878.f n * (P / n) ≤
      C * 2 ^ k * Nat.log 3 (Nat.log 3 (Nat.log 3 k)) * P

theorem main : H1 → H2 → OMA.R_Erdos878_erdos_878_parts_vi_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1
