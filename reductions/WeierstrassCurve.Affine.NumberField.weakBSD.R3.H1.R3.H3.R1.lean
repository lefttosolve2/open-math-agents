import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the Hasse-Weil meromorphic continuation of elliptic curves over CM
number fields `K` by extension degree and rational 2-torsion into three
arithmetic regimes:
H1: imaginary quadratic fields (`[K : ℚ] ≤ 2`, where unconditional modularity
    via Bianchi modular forms is proved by Caraiani-Newton);
H2: higher-degree CM fields (`[K : ℚ] > 2`) for elliptic curves with a
    `K`-rational 2-torsion point (where the mod-2 Galois representation is
    reducible and 2-isogeny / 3-adic modularity lifting methods apply);
H3: higher-degree CM fields (`[K : ℚ] > 2`) for elliptic curves with no
    `K`-rational 2-torsion point (where the 2-division polynomial has no root
    in `K` and 10-author CM potential automorphy applies). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R1

open HasseWeil NumberField

/-- Hasse-Weil meromorphic continuation over imaginary quadratic fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 2 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over higher-degree CM fields with a rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K →
    (∃ x : K, 4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» = 0) →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over higher-degree CM fields with no rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K →
    (∀ x : K, 4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» ≠ 0) →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H3 := by
  intro hquad h2tor hno2tor K _ _ _ _ E _
  classical
  by_cases hdeg : Module.finrank ℚ K ≤ 2
  · exact hquad K E hdeg
  · by_cases h2 : ∃ x : K, 4 * x ^ 3 + E.«b₂» * x ^ 2 + 2 * E.«b₄» * x + E.«b₆» = 0
    · exact h2tor K E (by omega) h2
    · exact hno2tor K E (by omega) (fun x hx => h2 ⟨x, hx⟩)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R1
