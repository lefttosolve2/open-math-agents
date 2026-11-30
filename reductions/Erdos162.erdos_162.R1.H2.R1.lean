import OMAReductions.R_Erdos162_erdos_162_R1

-- Reduction Erdos162.erdos_162.R1.H2.R1 of step Erdos162.erdos_162.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Cauchy Convergence Reduction of Erdős Problem 162 (`R1.H2.R1`)

Reduces `OMA.R_Erdos162_erdos_162_R1.H2` completely out of `∃ L : ℝ`, `Tendsto`, `𝓝`, and
division `/` into the cleared-denominator Cauchy criterion
`(m : ℝ) * |(F j α : ℝ) * Real.log k - (F k α : ℝ) * Real.log j| ≤ Real.log j * Real.log k`
for all `N ≤ j ≤ k` (`2 ≤ N`), lifting to convergence via `cauchySeq_tendsto_of_complete`.
-/

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1

open Filter Asymptotics Topology

def H1 : Prop :=
  (∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
      (m : ℝ) * |(Erdos162.F j α : ℝ) * Real.log (k : ℝ) -
        (Erdos162.F k α : ℝ) * Real.log (j : ℝ)| ≤ Real.log (j : ℝ) * Real.log (k : ℝ)) →
  (
    ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∃ L : ℝ,
      Tendsto (fun n : ℕ => (Erdos162.F n α : ℝ) / Real.log n) atTop (𝓝 L)
  )

def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
      (m : ℝ) * |(Erdos162.F j α : ℝ) * Real.log (k : ℝ) -
        (Erdos162.F k α : ℝ) * Real.log (j : ℝ)| ≤ Real.log (j : ℝ) * Real.log (k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos162_erdos_162_R1_H2_R1
