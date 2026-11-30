import OMAReductions.R_Erdos1192_erdos_1192_R1

-- Reduction Erdos1192.erdos_1192.R1.H2.R1 of step Erdos1192.erdos_1192.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Dyadic Second-Moment Reduction of Erdős Problem 1192 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1192_erdos_1192_R1.H2` completely out of `=O[atTop]`, `ℝ`, and
`Filter.atTop`, and restricts the second-moment partial sum
`∑ n ∈ range (x + 1), (f_r A r n) ^ 2` from all `x` down to dyadic powers `x = 2 ^ k`:
by monotonicity of nonnegative partial sums and dyadic bracketing `2 ^ k ≤ x < 2 ^ (k + 1)`,
a bound `C * 2 ^ k` at powers of two lifts to `(2 * C) * x` for all `x ≥ 2 ^ K`.
-/

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1

open Erdos1192 Filter Finset Asymptotics

def H1 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∃ A : Set ℕ,
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < f_r A r n) ∧
    (∃ C K : ℕ, ∀ k : ℕ, K ≤ k →
      ∑ n ∈ range (2 ^ k + 1), (f_r A r n) ^ 2 ≤ C * 2 ^ k)) →
  (
    ∀ r ≥ 3, ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))
  )

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ A : Set ℕ,
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < f_r A r n) ∧
    (∃ C K : ℕ, ∀ k : ℕ, K ≤ k →
      ∑ n ∈ range (2 ^ k + 1), (f_r A r n) ^ 2 ≤ C * 2 ^ k)

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1
