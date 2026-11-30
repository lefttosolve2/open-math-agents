import OMAReductions.R_Erdos13_erdos_13_variants_general_R3

-- Reduction Erdos13.erdos_13.variants.general.R3.H2.R1 of step Erdos13.erdos_13.variants.general.R3.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 13 (`R3.H2.R1`)

Reduces `OMA.R_Erdos13_erdos_13_variants_general_R3.H2` completely out of `ℝ`, `C : ℝ`, and
division `/ (r + 1)`: multiplying by `r + 1 > 0` reduces
`(A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C` losslessly to the pure-`ℕ` inequality
`(r + 1) * A.card ≤ N + C` with an integer constant `C : ℕ`.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1

open Finset

def H1 : Prop :=
  (∀ r : ℕ, 2 ≤ r → ∃ C : ℕ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (r + 1) * A.card ≤ N + C) →
  (
    ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
      (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
      (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C
  )

def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (r + 1) * A.card ≤ N + C

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1
