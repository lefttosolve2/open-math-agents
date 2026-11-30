import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the Hasse-Weil meromorphic continuation of elliptic curves over
totally real number fields `K` by the extension degree `[K : ℚ]` into three
arithmetic modularity regimes:
H1: degree at most `2` over `ℚ` (the rational field `ℚ` via Breuil-Conrad-
    Diamond-Taylor and real quadratic fields via Freitas-Le Hung-Siksek, where
    unconditional modularity of all elliptic curves is known);
H2: totally real cubic fields (`[K : ℚ] = 3`, where unconditional modularity of
    all elliptic curves is established by Derickx-Najman-Siksek);
H3: higher-degree totally real number fields (`[K : ℚ] ≥ 4`, where meromorphic
    continuation relies on Taylor potential automorphy and Brauer induction). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R1

open HasseWeil NumberField

/-- Hasse-Weil meromorphic continuation over `ℚ` and real quadratic fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 2 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over totally real cubic fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 3 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over totally real fields of degree at least `4`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H2 := by
  intro hle2 h3 hgt3 K _ _ _ _ E _
  by_cases h1 : Module.finrank ℚ K ≤ 2
  · exact hle2 K E h1
  · by_cases h2 : Module.finrank ℚ K = 3
    · exact h3 K E h2
    · exact hgt3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R1
