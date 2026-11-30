import OMAReductions.R_DescartesNumber_descartes_number_unique_R1

-- Reduction DescartesNumber.descartes_number_unique.R1.H2.R1 of step DescartesNumber.descartes_number_unique.R1.H2
-- Credit: @Oceanswave

/-!
# Root-and-Modulus Parameterization of Descartes Factorizations (`DescartesNumber`)

Unfolds `DescartesNumber.IsDescartesFactorization` and `DescartesNumber.descartesExample`,
substitutes `m = k ^ 2` and `w = 4 * t + 1`, cancels the common factor of `2` from
`σ 1 (k ^ 2) * (4 * t + 2) = 2 * k ^ 2 * (4 * t + 1)` to obtain
`σ 1 (k ^ 2) * (2 * t + 1) = k ^ 2 * (4 * t + 1)`, and transfers `Odd`, coprimality, `3 ≤ k`,
and `2 ≤ t` onto the parameters `(k, t)`.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  (∀ k t : ℕ, 3 ≤ k → Odd k → 2 ≤ t → (4 * t + 1).Composite →
    Nat.Coprime k (4 * t + 1) →
    σ 1 (k ^ 2) * (2 * t + 1) = k ^ 2 * (4 * t + 1) →
    k ^ 2 * (4 * t + 1) = 198585576189) →
  (∀ m w : ℕ, DescartesNumber.IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    m * w = DescartesNumber.descartesExample)

def H2 : Prop :=
  ∀ k t : ℕ, 3 ≤ k → Odd k → 2 ≤ t → (4 * t + 1).Composite →
    Nat.Coprime k (4 * t + 1) →
    σ 1 (k ^ 2) * (2 * t + 1) = k ^ 2 * (4 * t + 1) →
    k ^ 2 * (4 * t + 1) = 198585576189

theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1
