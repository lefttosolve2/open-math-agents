import OMAReductions.R_Erdos954_erdos_954_variants_upper_R1

-- Reduction Erdos954.erdos_954.variants.upper.R1.H2.R1 of step Erdos954.erdos_954.variants.upper.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Gap Bound for Rosen's Sequence

Reduces `OMA.R_Erdos954_erdos_954_variants_upper_R1.H2`
(`∀ ε > 0, ∀ᶠ k, rosen (k + 1) ≤ rosen k + ε * k ^ 2`) completely out of `ℝ` and `Filter.atTop`:
it suffices that for every integer `m ≥ 1`, there exists `K` such that for all `k ≥ K`,
`m * rosen (k + 1) ≤ m * rosen k + k ^ 2`.
-/

namespace OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R1

open Filter Erdos954

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * rosen (k + 1) ≤ m * rosen k + k ^ 2) →
  (
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (rosen (k + 1) : ℝ) ≤ rosen k + ε * (k : ℝ) ^ 2
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * rosen (k + 1) ≤ m * rosen k + k ^ 2

theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_variants_upper_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R1
