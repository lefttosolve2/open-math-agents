import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1
-- Credit: @LiJiaHua1024

/-! Split the vanishing of the 2-divisible 2-torsion in the Tate-Shafarevich
group for elliptic curves with full rational 2-torsion over a number field `K`
containing a square root of `-1` into three arithmetic regimes by degree and CM
structure:
H1: degree at most `2` over `ℚ` (uniquely the Gaussian field `ℚ(i)` since
    `-1` is a square in `K`, where explicit 2-descent and imaginary quadratic
    Iwasawa-theoretic methods apply);
H2: higher-degree CM number fields containing `√(-1)` (such as cyclotomic
    extensions `ℚ(ζ_{4m})`, where the 10-author CM potential automorphy theorem
    and anticyclotomic Euler-system methods apply);
H3: higher-degree non-CM totally complex number fields containing `√(-1)` (the
    genuinely open frontier outside CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

open NumberField

/-- Vanishing of 2-divisible 2-torsion in Sha over the Gaussian field `ℚ(i)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 2 →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

/-- Vanishing of 2-divisible 2-torsion in Sha over higher-degree CM fields containing `√(-1)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

/-- Vanishing of 2-divisible 2-torsion in Sha over higher-degree non-CM fields containing `√(-1)`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsCMField K →
    2 < Module.finrank ℚ K →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1 := by
  intro hquad hcm hnoncm K _ _ _ E _ hi h2 x hx hdiv
  classical
  by_cases hdeg : Module.finrank ℚ K ≤ 2
  · exact hquad K E hdeg hi h2 x hx hdiv
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E (by omega) hi h2 x hx hdiv
    · exact hnoncm K E hc (by omega) hi h2 x hx hdiv

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1
