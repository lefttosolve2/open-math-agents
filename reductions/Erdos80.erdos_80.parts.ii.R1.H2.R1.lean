import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1

-- Reduction Erdos80.erdos_80.parts.ii.R1.H2.R1 of step Erdos80.erdos_80.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Binary-Logarithm Reduction of Erdős Problem 80 part (ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos80_erdos_80_parts_ii_R1.H2` completely out of `Real.log`, `ℝ`, Vinogradov
notation `≫`, and `Filter.atTop` into the pure-`ℕ` binary-logarithm bound
`Nat.log 2 n ≤ C * f c n` for all sufficiently large `n`: using `n < 2 ^ (Nat.log 2 n + 1)` and
`Real.log 2 < 1`, every `n ≥ 2` satisfies `Real.log n ≤ 2 * Nat.log 2 n`.
-/

namespace OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

open Erdos80

def H1 : Prop :=
  (∀ c : ℝ, 0 < c → c ≤ 1 / 4 →
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → Nat.log 2 n ≤ C * f c n) →
  (
    ∀ c : ℝ, 0 < c → c ≤ 1 / 4 →
      (fun n : ℕ ↦ (f c n : ℝ)) ≫ (fun n : ℕ ↦ Real.log n)
  )

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 4 →
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → Nat.log 2 n ≤ C * f c n

theorem main : H1 → H2 → OMA.R_Erdos80_erdos_80_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1
