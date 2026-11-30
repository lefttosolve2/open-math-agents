import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib.Analysis.Meromorphic.Order

/-! Separate pole exclusion on the critical strip `1/2 < Re s ≤ 3/2` into:
(1) pole exclusion on the right half-strip `1 ≤ Re s ≤ 3/2`, and
(2) meromorphic functional-equation reflection across `Re s = 1` with a
nonvanishing analytic completion factor on `1/2 < Re s < 3/2`. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1

open scoped Topology

/-- Pole exclusion on the right half of the critical strip `1 ≤ Re z ≤ 3/2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    MeromorphicOn G {z | 1/2 < z.«re»} →
    (∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z) →
    ∀ z : ℂ, 1 ≤ z.«re» → z.«re» ≤ 3/2 → 0 ≤ meromorphicOrderAt G z

/-- Meromorphic functional-equation reflection across `Re z = 1`: there exists
a nonvanishing analytic completion factor `Φ` on `1/2 < Re z < 3/2` and a
nonzero root number `w` such that `Φ * G` agrees on a punctured neighborhood
of each strip point with `(w * Φ ∘ (2 - ·)) * (G ∘ (2 - ·))`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    MeromorphicOn G {z | 1/2 < z.«re»} →
    (∀ z : ℂ, 3/2 < z.«re» → G z = E.LSeries z) →
    ∃ (Φ : ℂ → ℂ) (w : ℂ),
      AnalyticOnNhd ℂ Φ {z | 1/2 < z.«re» ∧ z.«re» < 3/2} ∧
      (∀ z : ℂ, 1/2 < z.«re» → z.«re» < 3/2 → Φ z ≠ 0) ∧
      w ≠ 0 ∧
      ∀ z : ℂ, 1/2 < z.«re» → z.«re» < 3/2 →
        (Φ * G) =ᶠ[𝓝[≠] z] ((fun s ↦ w * Φ (2 - s)) * (G ∘ fun s ↦ (2 : ℂ) - s))

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro hright hsym K _ _ _ E _ G hG hmatch z hz1 hz2
  by_cases hge : (1 : ℝ) ≤ z.«re»
  · exact hright K E G hG hmatch z hge hz2
  · have hlt : z.«re» < 1 := lt_of_not_ge hge
    have hz32 : z.«re» < 3/2 := by linarith
    obtain ⟨Φ, w, hΦa, hΦne, hw, hfeq⟩ := hsym K E G hG hmatch
    let r : ℂ → ℂ := fun s ↦ (2 : ℂ) - s
    have hrz_re : (r z).«re» = 2 - z.«re» := by simp [r]
    have hra : AnalyticAt ℂ r z := analyticAt_const.«sub» analyticAt_id
    have hrd : HasDerivAt r (-1 : ℂ) z := by
      simpa using (hasDerivAt_const (x := z) (c := (2 : ℂ))).«sub» (hasDerivAt_id (x := z))
    have hrd_ne : deriv r z ≠ 0 := by
      rw [hrd.deriv]
      norm_num
    have hΦz : AnalyticAt ℂ Φ z := hΦa z ⟨hz1, hz32⟩
    have hΦrz : AnalyticAt ℂ Φ (r z) := hΦa (r z) ⟨by linarith, by linarith⟩
    have hΦ_comp : AnalyticAt ℂ (fun s ↦ w * Φ (r s)) z :=
      analyticAt_const.«mul» (hΦrz.comp hra)
    have hΦ_comp_ne : w * Φ (r z) ≠ 0 :=
      mul_ne_zero hw (hΦne (r z) (by linarith) (by linarith))
    have hord : meromorphicOrderAt G z = meromorphicOrderAt G (r z) := by
      calc meromorphicOrderAt G z
          = meromorphicOrderAt (Φ * G) z :=
            (meromorphicOrderAt_mul_of_ne_zero hΦz (hΦne z hz1 hz32)).symm
        _ = meromorphicOrderAt ((fun s ↦ w * Φ (r s)) * (G ∘ r)) z :=
            meromorphicOrderAt_congr (hfeq z hz1 hz32)
        _ = meromorphicOrderAt (G ∘ r) z :=
            meromorphicOrderAt_mul_of_ne_zero hΦ_comp hΦ_comp_ne
        _ = meromorphicOrderAt G (r z) :=
            meromorphicOrderAt_comp_of_deriv_ne_zero hra hrd_ne
    rw [hord]
    exact hright K E G hG hmatch (r z) (by linarith) (by linarith)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1
