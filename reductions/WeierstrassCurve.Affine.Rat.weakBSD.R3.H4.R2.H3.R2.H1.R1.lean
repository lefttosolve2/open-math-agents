import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the self-dual modularity input (`WeakFEPair ℂ` normalization) for
elliptic curves `E` over `ℚ` into three disjoint arithmetic regimes by the
denominator of the `j`-invariant `E.«j».den`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with
  everywhere potentially good reduction (handled by Breuil-Conrad-Diamond-Taylor);
- `H2`: non-integral `j`-invariant with even denominator (`E.«j».den ≠ 1` and
  `2 ∣ E.«j».den`), covering curves with potentially multiplicative reduction at `2`;
- `H3`: non-integral `j`-invariant with odd denominator (`E.«j».den ≠ 1` and
  `¬ 2 ∣ E.«j».den`), covering curves with potentially good reduction at `2` and
  potentially multiplicative reduction at some odd prime dividing `E.«j».den`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2_H1_R1

/-- Self-dual modularity input for elliptic curves over `ℚ` with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ (α : ℝ) (L G : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < α ∧ HasseWeil.HasAnalyticContinuation E L ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      IsStrongFEPair P ∧ P.k = 2 ∧ P.g = P.f ∧ P.Λ = G * L ∧
      (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) ∧
      ∀ t : ℝ, 0 < t → (P.f t).«re» =
        ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t)

/-- Self-dual modularity input for elliptic curves over `ℚ` with non-integral `j`-invariant
and even denominator `2 ∣ E.«j».den`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → 2 ∣ E.«j».den →
    ∃ (α : ℝ) (L G : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < α ∧ HasseWeil.HasAnalyticContinuation E L ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      IsStrongFEPair P ∧ P.k = 2 ∧ P.g = P.f ∧ P.Λ = G * L ∧
      (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) ∧
      ∀ t : ℝ, 0 < t → (P.f t).«re» =
        ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t)

/-- Self-dual modularity input for elliptic curves over `ℚ` with non-integral `j`-invariant
and odd denominator `¬ 2 ∣ E.«j».den`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → ¬ 2 ∣ E.«j».den →
    ∃ (α : ℝ) (L G : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < α ∧ HasseWeil.HasAnalyticContinuation E L ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      IsStrongFEPair P ∧ P.k = 2 ∧ P.g = P.f ∧ P.Λ = G * L ∧
      (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) ∧
      ∀ t : ℝ, 0 < t → (P.f t).«re» =
        ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2.H1 := by
  intro hInt hEven hOdd E _
  by_cases hj : E.«j».den = 1
  · exact hInt E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact hEven E hj h2d
    · exact hOdd E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2_H1_R1
