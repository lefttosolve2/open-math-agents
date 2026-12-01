import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity invariance under twists (`A.«j» = E.«j»`) into the three classical twist
families classified by the geometric automorphism group of an elliptic curve over `ℚ`:
- `H1`: sextic twists (`A.«j» = 0`, geometric automorphism group of order 6).
- `H2`: quartic twists (`A.«j» = 1728`, geometric automorphism group of order 4).
- `H3`: quadratic twists (`A.«j» ≠ 0` and `A.«j» ≠ 1728`, geometric automorphism group `{±1}`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R2

/-- Modularity invariance under sextic twists (`A.«j» = 0` and `A.«j» = E.«j»`). -/
def H1 : Prop :=
  ∀ (A E : WeierstrassCurve.Affine ℚ) [A.IsElliptic] [E.IsElliptic],
    A.«j» = 0 →
    A.«j» = E.«j» →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity invariance under quartic twists (`A.«j» = 1728` and `A.«j» = E.«j»`). -/
def H2 : Prop :=
  ∀ (A E : WeierstrassCurve.Affine ℚ) [A.IsElliptic] [E.IsElliptic],
    A.«j» = 1728 →
    A.«j» = E.«j» →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity invariance under quadratic twists (`A.«j» ≠ 0`, `A.«j» ≠ 1728`, and `A.«j» = E.«j»`). -/
def H3 : Prop :=
  ∀ (A E : WeierstrassCurve.Affine ℚ) [A.IsElliptic] [E.IsElliptic],
    A.«j» ≠ 0 →
    A.«j» ≠ 1728 →
    A.«j» = E.«j» →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 A E _ _ hj hmod
  classical
  by_cases h0 : A.«j» = 0
  · exact h1 A E h0 hj hmod
  · by_cases h1728 : A.«j» = 1728
    · exact h2 A E h1728 hj hmod
    · exact h3 A E h0 h1728 hj hmod

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R2
