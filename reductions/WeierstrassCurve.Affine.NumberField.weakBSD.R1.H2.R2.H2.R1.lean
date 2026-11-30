import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the finiteness of the 2-primary Tate-Shafarevich subgroup over a
number field `K` by the archimedean signature of `K` into three arithmetic
regimes:
H1: totally real number fields (where modularity over `ℚ` and real quadratic
    fields, Hilbert modular forms, and totally real potential automorphy apply);
H2: CM number fields (where the 10-author CM potential automorphy theorem and
    anticyclotomic Euler-system methods apply);
H3: mixed-signature non-CM number fields (the genuinely open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1

open NumberField

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H2 := by
  intro hreal hcm hmixed K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E
    · exact hmixed K E hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1
