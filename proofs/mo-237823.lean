import OMAStatements.S_mo_237823
import Mathlib

open Complex

theorem refl_deriv_237823 (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f (star z)) :
    DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
  set f' := deriv f (star z) with hf'
  have hF : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f')) (star z) :=
    hf.hasDerivAt.hasFDerivAt
  have hfun : (fun w => f (star w)) = f ∘ (conjCLE : ℂ →L[ℝ] ℂ) := by
    funext w
    simp [conjCLE_apply]
  set L : ℂ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ).comp
      (conjCLE : ℂ →L[ℝ] ℂ) with hL
  have hG : HasFDerivAt (fun w => f (star w)) L z := by
    rw [hfun]
    have h1 : HasFDerivAt f (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ))
        ((conjCLE : ℂ →L[ℝ] ℂ) z) := by
      have : (conjCLE : ℂ →L[ℝ] ℂ) z = star z := by simp [conjCLE_apply]
      rw [this]
      exact hF.restrictScalars ℝ
    exact h1.comp z (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have hLapply : ∀ h : ℂ, L h = (starRingEnd ℂ) h * f' := by
    intro h
    simp [hL, conjCLE_apply]
  constructor
  · intro hd
    have hc := hd.hasDerivAt
    set c := deriv (fun w => f (star w)) z
    have hR : HasFDerivAt (fun w => f (star w))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) z :=
      hc.hasFDerivAt.restrictScalars ℝ
    have hu := hR.unique hG
    have e1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hu
    have e2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T I) hu
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul, hLapply, map_one, one_mul, conj_I] at e1 e2
    rw [← e1] at e2
    have : 2 * (I * c) = 0 := by linear_combination e2
    have hI : I * c = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · norm_num at h
      · exact h
    rcases mul_eq_zero.mp hI with h | h
    · exact absurd h I_ne_zero
    · rw [← e1, h]
  · intro h0
    have hL0 : L = (0 : ℂ →L[ℂ] ℂ).restrictScalars ℝ := by
      ext h
      simp [hLapply, h0]
    rw [hL0] at hG
    exact (hasFDerivAt_of_restrictScalars ℝ hG rfl).differentiableAt

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hz hsz hfz hfsz
  intro F
  refine ⟨?_, ?_⟩
  · simp only [F, star_star]
    field_simp
  · rw [← refl_deriv_237823 f z hsz]
    constructor
    · intro hF
      have hfsz' : f ((starRingEnd ℂ) z) ≠ 0 := hfsz
      have hFz : F z ≠ 0 := by simp [F, hfz, hfsz']
      have hev : (fun w => f w / F w) =ᶠ[nhds z] (fun w => f (star w)) := by
        have hcont : ∀ᶠ w in nhds z, f w ≠ 0 := hz.continuousAt.eventually_ne hfz
        filter_upwards [hcont] with w hw
        simp only [F]
        by_cases hg : f (star w) = 0
        · rw [hg]
          simp
        · field_simp
      exact (hz.div hF hFz).congr_of_eventuallyEq hev.symm
    · intro hg
      exact hz.div hg hfsz
