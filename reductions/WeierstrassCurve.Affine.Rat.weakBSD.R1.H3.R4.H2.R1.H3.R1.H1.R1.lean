import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the local signed conductor functional equation near `s = 1` into three
disjoint arithmetic regimes determined by integrality of `E.«j»` and existence
of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good
  reduction) with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good
  reduction) without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative
  reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1_H1_R1

open Filter
open scoped Topology

/-- Local signed conductor functional equation for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      let U := fun s : ℂ => Complex.«exp» (s * (Real.«log» (Real.sqrt N / (2 * Real.pi)) : ℂ)) * Complex.Gamma s
      ∀ᶠ s : ℂ in 𝓝 1, (U * L) (2 - s) = ε * (U * L) s

/-- Local signed conductor functional equation for curves with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      let U := fun s : ℂ => Complex.«exp» (s * (Real.«log» (Real.sqrt N / (2 * Real.pi)) : ℂ)) * Complex.Gamma s
      ∀ᶠ s : ℂ in 𝓝 1, (U * L) (2 - s) = ε * (U * L) s

/-- Local signed conductor functional equation for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      let U := fun s : ℂ => Complex.«exp» (s * (Real.«log» (Real.sqrt N / (2 * Real.pi)) : ℂ)) * Complex.Gamma s
      ∀ᶠ s : ℂ in 𝓝 1, (U * L) (2 - s) = ε * (U * L) s

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 E _ L hL
  classical
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E L hL hj h2t
    · exact h2 E L hL hj h2t
  · exact h3 E L hL hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1_H1_R1
