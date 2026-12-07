import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1.H2.R1 of algebraic rank <= finite analytic rank
-- Credit: @meat-daemon-404
-- Stratifies rank(E(K)) <= d into rank 0 (holomorphy at s = 1, H1), rank 1 (H2), and higher rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1

open WeierstrassCurve

-- H1: For rank 0 elliptic curves over number fields, finite meromorphic order d at s = 1 satisfies 0 <= d.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (d : ℤ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    Module.finrank ℤ E.Point = 0 →
    0 ≤ d

-- H2: For rank 1 elliptic curves over number fields, finite meromorphic order d at s = 1 satisfies 1 <= d.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (d : ℤ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    Module.finrank ℤ E.Point = 1 →
    1 ≤ d

-- H3: For elliptic curves of algebraic rank >= 2 over number fields, finite meromorphic order d at s = 1 satisfies rank <= d.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (d : ℤ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    2 ≤ Module.finrank ℤ E.Point →
    (Module.finrank ℤ E.Point : ℤ) ≤ d

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L d hL hd
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · have h := h1 K E L d hL hd hr0; omega
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · have h := h2 K E L d hL hd hr1; omega
  exact h3 K E L d hL hd (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1
