import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4
-- Credit: @LiJiaHua1024

/-! Split the factorial-normalized logarithmic Dirichlet moment bound at `s = 4`
for elliptic curves over mixed-signature non-CM number fields `K` into three
arithmetic regimes by field degree over `ℚ` and `K`-rational 2-torsion:
H1: degree at most `3` over `ℚ` (uniquely complex cubic fields of signature
    `(1, 1)`, since every number field of degree at most `2` is either totally
    real or CM);
H2: higher-degree (`4 ≤ [K : ℚ]`) mixed-signature non-CM fields where `E` has a
    non-trivial `K`-rational 2-torsion point (reducible mod-2 Galois
    representation);
H3: higher-degree (`4 ≤ [K : ℚ]`) mixed-signature non-CM fields where `E` has
    trivial `K`-rational 2-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R2

open NumberField

/-- Logarithmic Dirichlet moment bound over complex cubic mixed-signature non-CM fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    Module.finrank ℚ K ≤ 3 →
    ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.«logMul»^[n] (fun k : ℕ => (E.LFunction k : ℂ))) 4 / n.factorial‖ *
        (r : ℝ) ^ n ≤ C

/-- Logarithmic Dirichlet moment bound over degree `≥ 4` mixed-signature non-CM fields for curves
with a non-trivial `K`-rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    4 ≤ Module.finrank ℚ K →
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.«logMul»^[n] (fun k : ℕ => (E.LFunction k : ℂ))) 4 / n.factorial‖ *
        (r : ℝ) ^ n ≤ C

/-- Logarithmic Dirichlet moment bound over degree `≥ 4` mixed-signature non-CM fields for curves
with trivial `K`-rational 2-torsion. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    4 ≤ Module.finrank ℚ K →
    (∀ P : E.Point, 2 • P = 0 → P = 0) →
    ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.«logMul»^[n] (fun k : ℕ => (E.LFunction k : ℂ))) 4 / n.factorial‖ *
        (r : ℝ) ^ n ≤ C

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H4 := by
  intro hdeg htor hnotor K _ _ _ E _ hnr hncm r
  classical
  by_cases hd : Module.finrank ℚ K ≤ 3
  · exact hdeg K E hnr hncm hd r
  · have hd4 : 4 ≤ Module.finrank ℚ K := by omega
    by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
    · exact htor K E hnr hncm hd4 ht r
    · refine hnotor K E hnr hncm hd4 ?_ r
      intro P h2P
      by_contra hne
      exact ht ⟨P, hne, h2P⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R2
