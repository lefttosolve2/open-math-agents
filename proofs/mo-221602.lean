import OMAStatements.S_mo_221602
import Mathlib

open MeasureTheory Set
open scoped FourierTransform
open OMA.S_mo_221602

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hfc hfi hFi T hT
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hinv : f 0 = ∫ w, 𝓕 f w := by
    have := hfi.fourierInv_fourier_eq hFi (v := 0) hfc.continuousAt
    rw [← this, Real.fourierInv_eq]
    simp
  have hK : ∀ x : ℝ, x ≠ 0 → ∫ w in band T, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) =
      ((Real.sin (T * x) / x : ℝ) : ℂ) / Real.pi := by
    intro x hx
    have hle : -(T / (2 * Real.pi)) ≤ T / (2 * Real.pi) := by
      have : 0 ≤ T / (2 * Real.pi) := by positivity
      linarith
    set c : ℂ := -2 * Real.pi * x * Complex.I with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      simp_all [Complex.I_ne_zero]
    have hint : ∀ w : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) = Complex.exp (c * w) := by
      intro w; congr 1; rw [hc]; push_cast; ring
    simp_rw [hint]
    rw [band, ← intervalIntegral.integral_of_le hle, integral_exp_mul_complex hc0]
    have e1 : c * ((T / (2 * Real.pi) : ℝ) : ℂ) = -((T * x : ℝ) : ℂ) * Complex.I := by
      rw [hc]; push_cast; field_simp
    have e2 : c * ((-(T / (2 * Real.pi)) : ℝ) : ℂ) = ((T * x : ℝ) : ℂ) * Complex.I := by
      rw [hc]; push_cast; field_simp
    rw [e1, e2, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin, hc]
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    field_simp
    linear_combination -(Complex.exp (-(↑(T * x) * Complex.I)) - Complex.exp (↑(T * x) * Complex.I)) *
      Complex.I_mul_I
  have hFint : Integrable (Function.uncurry fun (w x : ℝ) =>
      Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x)
      ((volume.restrict (band T)).prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖)
        ((volume.restrict (band T)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (band T)) := by
        haveI : IsFiniteMeasure (volume.restrict (band T)) := by
          rw [band]; exact isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
        exact integrable_const _
      exact h1.mul_prod hfi.norm
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (by fun_prop)).mul continuous_const)).smul (hfc.comp continuous_snd)
    · simp only [Function.uncurry, norm_smul, one_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF : ∫ w in band T, 𝓕 f w = ∫ x, ((Real.sin (T * x) / x : ℝ) : ℂ) / Real.pi * f x := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    rw [integral_integral_swap hFint]
    apply integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [integral_smul_const, hK x hx, smul_eq_mul]
  have hsplit := integral_add_compl (s := band T) (by rw [band]; exact measurableSet_Ioc) hFi
  have key : f 0 - (1 / (Real.pi : ℂ)) *
      (∫ x : ℝ, f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) = ∫ w in (band T)ᶜ, 𝓕 f w := by
    rw [hinv, ← hsplit, hF, ← integral_const_mul]
    have : (∫ x : ℝ, ((Real.sin (T * x) / x : ℝ) : ℂ) / Real.pi * f x) =
        ∫ x : ℝ, 1 / (Real.pi : ℂ) * (f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) := by
      congr 1; funext x; ring
    rw [this, add_sub_cancel_left]
  rw [key]
  exact norm_integral_le_integral_norm _
