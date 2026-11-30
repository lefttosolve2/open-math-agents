import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2
-- Credit: @LiJiaHua1024

/-! Discharge all central orders a ≤ 1 unconditionally and split the remaining
one-unit upper bound into the order-2 positive-rank threshold (requiring a single
non-torsion point) and the higher-order regime a ≥ 3. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R2

/-- An elliptic curve over a number field whose Hasse–Weil L-function has central
order 2 has positive Mordell–Weil rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((2 : ℤ) : WithTop ℤ) →
    1 ≤ Module.finrank ℤ E.Point

/-- For central orders a ≥ 3, the analytic order exceeds the Mordell–Weil rank by
at most one. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, 3 ≤ a → meromorphicOrderAt L 1 = a →
      a ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H2 := by
  intro h1 h2 K _ _ _ E _ L hL a ha
  by_cases hle : a ≤ 1
  · have h0 : (0 : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := Int.«natCast_nonneg» _
    omega
  · by_cases h2eq : a = 2
    · subst h2eq
      have hpos : 1 ≤ Module.finrank ℤ E.Point := h1 K E L hL ha
      have hpos' : (1 : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := by exact_mod_cast hpos
      omega
    · have h3 : 3 ≤ a := by omega
      exact h2 K E L hL a h3 ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R2
