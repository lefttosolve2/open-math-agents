import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

/-!
# Completed L-Function Analyticity via Hasse-Weil Continuation and GammaC Non-Vanishing

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2` (existence of an
analytic function `F` on `{s | 1 / 2 < s.re}` with `F s * (Gammaℂ s)⁻¹ ^ [K : ℚ] = E.LSeries s`
for `3 / 2 < s.re` when `1 < [K : ℚ]`) to two canonical hypotheses:

- `H1` (Hasse-Weil analytic continuation on `{s | 1 / 2 < s.re}`): every elliptic curve `E/K`
  with `1 < [K : ℚ]` admits an analytic function `L` on `{s | 1 / 2 < s.re}` agreeing with
  `E.LSeries` on `{s | 3 / 2 < s.re}`.
- `H2` (Analyticity and non-vanishing of `Complex.Gammaℂ`): `Complex.Gammaℂ` is analytic on
  `{s | 1 / 2 < s.re}` and non-zero on `{s | 3 / 2 < s.re}`.

In `main`, we set `F s = L s * (Complex.Gammaℂ s) ^ Module.finrank ℚ K`, establish
`AnalyticOnNhd ℂ F {s | 1 / 2 < s.re}` from closure of analyticity under products and powers,
and cancel `(Gammaℂ s) ^ d * ((Gammaℂ s)⁻¹) ^ d = 1` on `{s | 3 / 2 < s.re}`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1

/-- Hasse-Weil analytic continuation of `E.LSeries` to `{s : ℂ | 1 / 2 < s.re}` for number
fields `K` of degree `1 < [K : ℚ]`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Analyticity of `Complex.Gammaℂ` on `{s : ℂ | 1 / 2 < s.re}` and non-vanishing on
`{s : ℂ | 3 / 2 < s.re}`. -/
def H2 : Prop :=
  AnalyticOnNhd ℂ Complex.Gammaℂ {s : ℂ | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 3 / 2 < s.re → Complex.Gammaℂ s ≠ 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hdeg
  obtain ⟨L, hL_ana, hL_eq⟩ := h1 K E hdeg
  obtain ⟨hG_ana, hG_ne⟩ := h2
  let d : ℕ := Module.finrank ℚ K
  refine ⟨fun s ↦ L s * (Complex.Gammaℂ s) ^ d, ?_, ?_⟩
  · exact hL_ana.mul (hG_ana.pow d)
  · intro s hs
    have hne : Complex.Gammaℂ s ≠ 0 := hG_ne s hs
    calc (L s * (Complex.Gammaℂ s) ^ d) * ((Complex.Gammaℂ s)⁻¹) ^ d
        = L s * ((Complex.Gammaℂ s * (Complex.Gammaℂ s)⁻¹) ^ d) := by rw [mul_assoc, ← mul_pow]
      _ = L s * (1 : ℂ) ^ d := by rw [mul_inv_cancel₀ hne]
      _ = L s := by simp
      _ = E.LSeries s := hL_eq s hs

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1
