import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the rapid cusp-decay bound for the additive-twist kernel of an elliptic
curve `E / Q` into three disjoint cusp-level regimes determined by the
denominator `r.den` of the rational cusp `r`:
- `H1`: integral cusps (`r.den = 1`, equivalently `r` an integer), reducing to
  the untwisted infinity cusp where the additive character is trivial.
- `H2`: non-integral even-denominator cusps (`r.den ≠ 1` and `Even r.den`),
  isolating wild 2-adic ramification in the additive twist.
- `H3`: non-integral odd-denominator cusps (`r.den ≠ 1` and `Odd r.den`), where
  odd-level Dirichlet-character Gauss-sum expansions apply.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R2

/-- Rapid cusp decay at integral cusps (`r.den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ) (p : ℝ),
    r.den = 1 →
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ))
      (fun y : ℝ ↦ y ^ p)

/-- Rapid cusp decay at non-integral even-denominator cusps (`r.den ≠ 1` and `Even r.den`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ) (p : ℝ),
    r.den ≠ 1 → Even r.den →
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ))
      (fun y : ℝ ↦ y ^ p)

/-- Rapid cusp decay at non-integral odd-denominator cusps (`r.den ≠ 1` and `Odd r.den`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ) (p : ℝ),
    r.den ≠ 1 → Odd r.den →
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ))
      (fun y : ℝ ↦ y ^ p)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 E _ r p
  by_cases hden : r.den = 1
  · exact h1 E r p hden
  · rcases Nat.even_or_odd r.den with heven | hodd
    · exact h2 E r p hden heven
    · exact h3 E r p hden hodd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R2
