import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2

-- Reduction Erdos542.erdos_542.variants.one_add_little_o.R2.H2.R1 of step Erdos542.erdos_542.variants.one_add_little_o.R2.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reciprocal-Sum Cleared-Denominator Reduction of Erdős Problem 542 (`R2.H2.R1`)

Reduces `OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H2` completely out of `ℝ`,
reciprocals `1 / (a : ℝ)`, `η > 0`, and `Filter.atTop`: multiplying by `m * ∏ b ∈ A, b`
(which is positive since `n < K * a` forces `0 < a` for `n ≥ 1`) reduces
`∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η` to the pure-`ℕ` inequality
`m * ∑ a ∈ A, (∏ b ∈ A, b) / a ≤ (m + 1) * ∏ b ∈ A, b`.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1

open Erdos542 Finset Filter
open scoped Topology

def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      m * ∑ a ∈ A, (∏ b ∈ A, b) / a ≤ (m + 1) * ∏ b ∈ A, b) →
  (
    ∀ K : ℕ, 1 ≤ K → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℕ, IsLcmFree n A → (∀ a ∈ A, n < K*a) →
        ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η
  )

def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      m * ∑ a ∈ A, (∏ b ∈ A, b) / a ≤ (m + 1) * ∏ b ∈ A, b

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1
