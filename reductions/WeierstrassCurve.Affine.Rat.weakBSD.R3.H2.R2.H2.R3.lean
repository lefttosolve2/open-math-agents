import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R3 of congruent-number non-vanishing theorem
-- Credit: @meat-daemon-404
-- Splits the congruent-number rank-0 theorem into odd squarefree n (H1) and even squarefree n (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R3

open WeierstrassCurve

-- H1: Congruent-number non-vanishing theorem for odd squarefree integers n.
def H1 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n → Odd n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ (n : ℤ) * w ^ 2

-- H2: Congruent-number non-vanishing theorem for even squarefree integers n.
def H2 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n → Even n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    let E : WeierstrassCurve.Affine ℚ := v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ (n : ℤ) * w ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H2 := by
  intro h1 h2 n v L hsq hcond
  rcases Nat.even_or_odd n with hev | hodd
  · exact h2 n v L hsq hev hcond
  · exact h1 n v L hsq hodd hcond

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R3
