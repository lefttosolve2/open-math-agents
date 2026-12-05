import OMAStatements.S_mo_237823
open Complex
open OMA.S_mo_237823
namespace OMAAux_S_mo_237823

theorem main_aux : ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ f z → DifferentiableAt ℂ f (star z) →
  f z ≠ 0 → f (star z) ≠ 0 →
  let F := fun w => f w / f (star w)
  F z * F (star z) = 1 ∧
  (DifferentiableAt ℂ F z ↔ deriv f (star z) = 0)  := by
  intro f z hf hfs hz hzs F
  have e1 : F z * F (star z) = 1 := by
    simp only [F, star_star]
    field_simp
  refine ⟨e1, ?_⟩
  set g : ℂ → ℂ := fun w => f (star w) with hg
  have hgc : ContinuousAt g z := hfs.continuousAt.comp continuous_star.continuousAt
  have hFg : DifferentiableAt ℂ F z ↔ DifferentiableAt ℂ g z := by
    constructor
    · intro hF
      have hFz : F z ≠ 0 := div_ne_zero hz hzs
      have ev : g =ᶠ[nhds z] fun w => f w / F w := by
        filter_upwards [hf.continuousAt.eventually_ne hz, hgc.eventually_ne hzs] with w h1 h2
        simp only [F, g] at h2 ⊢
        rw [div_div_cancel₀ h1]
      exact (hf.div hF hFz).congr_of_eventuallyEq ev
    · intro hG
      exact hf.div hG hzs
  rw [hFg]
  have hH : HasDerivAt (fun w => star (g w)) (star (deriv f (star z))) z := by
    have := hfs.hasDerivAt.conj_conj
    simp only [starRingEnd_apply, star_star] at this
    exact this
  have hR : HasFDerivAt (𝕜 := ℝ) g
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.toSpanSingleton ℂ (star (deriv f (star z)))).restrictScalars ℝ)) z := by
    have h1 := hH.hasFDerivAt.restrictScalars ℝ
    have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h1
    have e : g = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun w => star (g w) := by
      funext w
      simp
    rw [e]
    exact h2
  constructor
  · intro hG
    have h3 := hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have u := h3.unique hR
    have a1 := DFunLike.congr_fun u (1 : ℂ)
    have a2 := DFunLike.congr_fun u Complex.I
    simp at a1 a2
    rw [← a1] at a2
    have h0 : deriv g z = 0 := by
      have h2 : Complex.I * deriv g z = 0 := by linear_combination a2 / 2
      exact (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
    rw [h0] at a1
    exact a1.symm
  · intro h0
    have z0 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (star (deriv f (star z)))).restrictScalars ℝ) =
        (0 : ℂ →L[ℂ] ℂ).restrictScalars ℝ := by
      have h0c : deriv f ((starRingEnd ℂ) z) = 0 := h0
      ext
      simp [h0c]
    exact (hasFDerivAt_of_restrictScalars ℝ hR z0.symm).differentiableAt
end OMAAux_S_mo_237823

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by exact @OMAAux_S_mo_237823.main_aux
