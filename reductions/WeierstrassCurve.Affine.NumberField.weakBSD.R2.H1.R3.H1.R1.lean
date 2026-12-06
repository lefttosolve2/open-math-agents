import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H1.R1 of L-series abscissa <= 3/2 over number fields
-- Credit: @meat-daemon-404
-- Factors absolute convergence for Re(s) > 3/2 into the Hasse-Ramanujan coefficient bound |a_n| <= C * n^(1/2 + eps) (H1) and a general Dirichlet series abscissa lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H1_R1

-- H1: Hasse-Ramanujan coefficient growth bound for L-series coefficients of elliptic curves over number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)

-- H2: General Dirichlet series abscissa lemma: coefficient growth O(n^(1/2 + eps)) for all eps > 0 implies abscissaOfAbsConv <= 3/2.
def H2 : Prop :=
  ∀ (f : ℕ → ℂ),
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖f n‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) →
    LSeries.abscissaOfAbsConv f ≤ ((3 / 2 : ℝ) : EReal)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H1 := by
  intro h1 h2 K _ _ _ E _
  exact h2 (fun n ↦ (E.LFunction n : ℂ)) (fun ε hε ↦ h1 K E ε hε)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H1_R1
