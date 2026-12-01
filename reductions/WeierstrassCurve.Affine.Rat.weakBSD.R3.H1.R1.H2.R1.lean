import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.H2
-- Credit: @LiJiaHua1024
--
-- Potential reduction type decomposition of absolute convergence of the Hasse-Weil Dirichlet series
-- on Re(s) > 3/2 via the denominator of the j-invariant:
-- H1: Integral j-invariant (everywhere potentially good reduction): LSeriesSummable on Re(s) > 3/2.
-- H2: Non-integral j-invariant with even denominator (potential multiplicative reduction at p = 2):
--     LSeriesSummable on Re(s) > 3/2.
-- H3: Non-integral j-invariant with odd denominator (potential multiplicative reduction only at odd
--     primes): LSeriesSummable on Re(s) > 3/2.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∀ s : ℂ, 3 / 2 < s.«re» →
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → 2 ∣ E.«j».den →
    ∀ s : ℂ, 3 / 2 < s.«re» →
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ¬ 2 ∣ E.«j».den →
    ∀ s : ℂ, 3 / 2 < s.«re» →
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 h3 E _ s hs
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj s hs
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d s hs
    · exact h3 E hj h2d s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H2_R1
