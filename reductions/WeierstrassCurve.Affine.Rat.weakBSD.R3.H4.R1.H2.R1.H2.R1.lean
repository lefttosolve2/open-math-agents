import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H2.R1 split into analytic rank 2 vs analytic rank >= 3
-- Credit: @meat-daemon-404
-- Splits coset bound for analytic rank r >= 2 into rank 2 (H1) and rank >= 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Analytic rank 2.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 2 →
    ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Finset E.Point,
      (∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + n • S) ∧ R.card < n ^ (2 + 2)

-- H2: Analytic rank >= 3.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 3 ≤ r → meromorphicOrderAt L 1 = r →
    ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Finset E.Point,
      (∀ P : E.Point, ∃ Q ∈ R, ∃ S : E.Point, P = Q + n • S) ∧ R.card < n ^ (r + 2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1.H2 := by
  intro h1 h2 E _ L r hL hr hord
  by_cases hr2 : r = 2
  · subst hr2
    exact h1 E L hL hord
  · exact h2 E L r hL (by omega) hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1
