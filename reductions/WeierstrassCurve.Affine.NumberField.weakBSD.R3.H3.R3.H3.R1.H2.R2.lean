import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Reduce non-vanishing of the meromorphic germ of L at s = 1 to analyticity of L
along the real ray (3/2, ∞) and existence of a real point x > 3/2 where the
Hasse-Weil L-series E.LSeries x is nonzero. Agreement on Re s > 3/2 gives
meromorphic order 0 at x, and the meromorphic identity principle propagates finite
order to s = 1. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R2

/-- Every Hasse-Weil meromorphic continuation is analytic along the real ray (3/2, ∞). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ x : ℝ, (3 / 2 : ℝ) < x → AnalyticAt ℂ L (x : ℂ)

/-- The Hasse-Weil L-series of every elliptic curve over a number field is nonzero at
some real point x > 3/2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ x : ℝ, (3 / 2 : ℝ) < x ∧ E.LSeries (x : ℂ) ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨x, hx, hne⟩ := h2 K E
  have hAn : AnalyticAt ℂ L (x : ℂ) := h1 K E L hL x hx
  have hLne : L (x : ℂ) ≠ 0 := by
    rw [hL.2 (x : ℂ) (by simpa using hx)]
    exact hne
  have hz : meromorphicOrderAt L (x : ℂ) = 0 := by
    rw [hAn.meromorphicOrderAt_eq, hAn.analyticOrderAt_eq_zero.«mpr» hLne]
    rfl
  exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.«mp» ⟨(x : ℂ), by rw [hz]; simp⟩) 1

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R2
