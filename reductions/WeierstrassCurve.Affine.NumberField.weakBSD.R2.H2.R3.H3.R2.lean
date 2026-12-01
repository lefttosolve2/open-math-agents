import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3
import Mathlib

/-!
# Rank Upper Bound via Global Analytic Continuation and Vanishing of Central Derivatives

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3`
(`meromorphicOrderAt L 1 = a → Module.finrank ℤ E.Point ≤ a + 1`) to two canonical
hypotheses:

- `H1` (Hasse-Weil global analytic continuation): every elliptic curve `E` over a number
  field `K` admits an entire analytic continuation `F` of `E.LSeries`.
- `H2` (Vanishing of central derivatives below the Mordell-Weil rank): for every entire
  analytic continuation `F` of `E.LSeries`, `iteratedDeriv j F 1 = 0` for all
  `j < Module.finrank ℤ E.Point`.

In `main`, we identify `meromorphicOrderAt L 1 = meromorphicOrderAt F 1` via
`HasseWeil.HasMeromorphicContinuation.unique`, extract the finite `analyticOrderAt F 1 = m`,
and compute `iteratedDeriv m F 1 = m! * g 1 ≠ 0` by induction to force
`Module.finrank ℤ E.Point ≤ m = a ≤ a + 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2

open scoped Topology

private lemma iteratedDeriv_pow_sub_mul (m : ℕ) (z₀ : ℂ) :
    ∀ (g : ℂ → ℂ), AnalyticAt ℂ g z₀ →
      iteratedDeriv m (fun z ↦ (z - z₀) ^ m * g z) z₀ = (m.factorial : ℂ) * g z₀ := by
  induction m with
  | zero =>
    intro g _
    simp
  | succ m ih =>
    intro g hg
    let g₁ : ℂ → ℂ := fun z ↦ ((m + 1 : ℕ) : ℂ) * g z + (z - z₀) * deriv g z
    have hg₁_an : AnalyticAt ℂ g₁ z₀ :=
      (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
    have hderiv_ev : deriv (fun z ↦ (z - z₀) ^ (m + 1) * g z) =ᶠ[𝓝 z₀]
        fun z ↦ (z - z₀) ^ m * g₁ z := by
      refine hg.eventually_analyticAt.mono fun z hz ↦ ?_
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m) z := by
        simpa using (hasDerivAt_id z |>.sub_const z₀).fun_pow (m + 1)
      have h2 : HasDerivAt g (deriv g z) z := hz.differentiableAt.hasDerivAt
      rw [(h1.fun_mul h2).deriv]
      dsimp only [g₁]
      ring
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hderiv_ev, ih g₁ hg₁_an]
    dsimp only [g₁]
    simp only [sub_self, zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Global analytic continuation of the Hasse-Weil L-series over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ F : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E F

/-- Vanishing of the central derivatives `iteratedDeriv j F 1 = 0` for all
`j < Module.finrank ℤ E.Point`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F →
    ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j F 1 = 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H3 := by
  intro h1 h2 K _ _ _ E _ L hL a hord
  obtain ⟨F, hF⟩ := h1 K E
  have huniq : L =ᶠ[𝓝[≠] 1] F :=
    HasseWeil.HasMeromorphicContinuation.unique hL hF.hasMeromorphicContinuation 1
  have hmero : meromorphicOrderAt F 1 = (a : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr huniq, hord]
  rw [(hF.1 1).meromorphicOrderAt_eq] at hmero
  cases hordF : analyticOrderAt F 1 with
  | top =>
    rw [hordF] at hmero
    simp at hmero
  | coe m =>
    rw [hordF] at hmero
    have ha_eq : (m : ℤ) = a := by
      simp only [ENat.map_natCast, WithTop.coe_eq_coe] at hmero
      exact hmero
    have hm_le : Module.finrank ℤ E.Point ≤ m := by
      by_contra hlt
      push Not at hlt
      have hzero : iteratedDeriv m F 1 = 0 := h2 K E F hF m hlt
      obtain ⟨g, hg_an, hg_ne, hFg⟩ := (hF.1 1).analyticOrderAt_eq_natCast.mp hordF
      have hFg' : F =ᶠ[𝓝 1] fun z ↦ (z - 1) ^ m * g z := by
        refine hFg.mono fun z hz ↦ ?_
        simpa [smul_eq_mul] using hz
      have hderiv_eq : iteratedDeriv m F 1 = (m.factorial : ℂ) * g 1 := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq m hFg']
        exact iteratedDeriv_pow_sub_mul m 1 g hg_an
      have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hderiv_eq] at hzero
      exact mul_ne_zero hfac_ne hg_ne hzero
    omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R2
