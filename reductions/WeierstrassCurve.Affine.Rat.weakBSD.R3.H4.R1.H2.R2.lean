import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R2 of height counting upper bound over Q
-- Credit: @meat-daemon-404
-- Stratifies the height-box point counting upper bound S.card < B^(r+1) into analytic rank 2 (H1), rank 3 (H2), and rank >= 4 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R2

def HasHeightCountingBound (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℕ, 0 < B ∧ ∀ S : Finset E.Point,
    (∀ P ∈ S, Height.logHeight P.xRep ≤ C * (B : ℝ) ^ 2) → S.card < B ^ (r + 1)

-- H1: Height-box counting upper bound for rational elliptic curves of analytic rank 2.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (2 : ℕ) →
    HasHeightCountingBound E 2

-- H2: Height-box counting upper bound for rational elliptic curves of analytic rank 3.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (3 : ℕ) →
    HasHeightCountingBound E 3

-- H3: Height-box counting upper bound for rational elliptic curves of analytic rank r >= 4.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 4 ≤ r → meromorphicOrderAt L 1 = r →
    HasHeightCountingBound E r

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H2 := by
  intro h1 h2 h3 E _ L r hL hr2 hord
  by_cases h2eq : r = 2
  · subst h2eq; exact h1 E L hL hord
  by_cases h3eq : r = 3
  · subst h3eq; exact h2 E L hL hord
  exact h3 E L r hL (by omega) hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R2
