import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2.R1 split into odd vs even squarefree congruent-number parameters
-- Credit: @meat-daemon-404
-- Splits existence of infinite-order point on congruent-number curve into odd n (H1) and even n (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: Odd squarefree n.
def H1 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ), Squarefree n → Odd n →
    (∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) →
    ∃ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      ¬ IsOfFinAddOrder P

-- H2: Even squarefree n.
def H2 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ), Squarefree n → Even n →
    (∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) →
    ∃ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      ¬ IsOfFinAddOrder P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 n v hsq
  rcases Nat.even_or_odd n with he | ho
  · exact h2 n v hsq he
  · exact h1 n v hsq ho

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H2_R1
