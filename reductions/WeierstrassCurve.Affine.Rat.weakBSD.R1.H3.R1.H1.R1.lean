import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.R1 of LSeriesSummable for Re(s) > 3/2 over Q
-- Credit: @meat-daemon-404
-- Factors L-series summability for Re(s) > 3/2 into the Hasse-Ramanujan coefficient bound (H1) and a general Dirichlet series summability lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H1_R1

-- H1: Hasse-Ramanujan coefficient bound |a_n| <= C * n^(1/2 + eps) for rational elliptic curves.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)

-- H2: General Dirichlet series summability lemma: O(n^(1/2 + eps)) growth implies LSeriesSummable for Re(s) > 3/2.
def H2 : Prop :=
  ∀ (f : ℕ → ℂ),
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖f n‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) →
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable f s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H1 := by
  intro h1 h2 E _ s hs
  exact h2 (fun n ↦ (E.LFunction n : ℂ)) (fun ε hε ↦ h1 E ε hε) s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H1_R1
