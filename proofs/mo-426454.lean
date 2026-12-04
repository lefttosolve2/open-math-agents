import OMAStatements.S_mo_426454
import Mathlib

open Complex Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OMA.X_mo_426454

lemma directional (z e : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => OMA.S_mo_426454.u (z + (t : ℂ) * e))
      (2 * (z.re * e.re + z.im * e.im) / normSq z) 0 := by
  have ha : HasDerivAt (fun t : ℝ => z.re + t * e.re) e.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.re).const_add z.re
  have hb : HasDerivAt (fun t : ℝ => z.im + t * e.im) e.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.im).const_add z.im
  have hN : HasDerivAt (fun t : ℝ => normSq (z + (t : ℂ) * e))
      (2 * (z.re * e.re + z.im * e.im)) 0 := by
    have hEq (t : ℝ) :
        normSq (z + (t : ℂ) * e) = (z.re + t * e.re)^2 + (z.im + t * e.im)^2 := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
    simp_rw [hEq]
    convert (ha.pow 2).add (hb.pow 2) using 1 <;> first | rfl | (simp <;> ring) | ring
  have hNz : normSq (z + (↑(0 : ℝ) : ℂ) * e) ≠ 0 := by
    simpa using (mt Complex.normSq_eq_zero.mp hz)
  simpa [OMA.S_mo_426454.u, Complex.sq_norm] using hN.log hNz

lemma not_memLp_inverse_ball (r : ℝ) (hr : 0 < r) :
    ¬ MemLp (fun z : ℂ => z⁻¹) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
  let B := fun s : ℝ => Metric.ball (0 : ℂ) s
  let μ := volume.restrict (B r)
  let G := fun z : ℂ => ‖z⁻¹‖ ^ 2
  intro h
  have hG : Integrable G μ := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hμ (s : ℝ) (hs : s ≤ r) : μ (B s) = volume (B s) := by
    change (volume.restrict (B r)) (B s) = volume (B s)
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr (Metric.ball_subset_ball hs)]
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ r := by
    exact (show ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < r from Iio_mem_nhds hr).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h => h.le
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
  have hvol : Tendsto (μ ∘ B) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => ENNReal.ofReal (s ^ 2 * Real.pi)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hT : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ 2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (hcont.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
    apply hT.congr'
    filter_upwards [hsmall, hpos] with s hs hs'
    rw [Function.comp_apply, hμ s hs]
    change ENNReal.ofReal (s ^ 2 * Real.pi) = volume (Metric.ball (0 : ℂ) s)
    rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hs'.le]
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hT := hG.tendsto_setIntegral_nhds_zero hvol
  have hlarge (s : ℝ) (hs : 0 < s) (hsr : s ≤ r) :
      Real.pi ≤ ∫ z in B s, G z ∂μ := by
    have hm : μ.real (B s) = s ^ 2 * Real.pi := by
      rw [measureReal_def, hμ s hsr]
      change (volume (Metric.ball (0 : ℂ) s)).toReal = _
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le]
      rfl
    have hi : IntegrableOn (fun _ : ℂ => (s⁻¹) ^ 2) (B s) μ := by
      apply integrableOn_const (C := (s⁻¹) ^ 2) ?_
      rw [hμ s hsr]
      exact (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) s).measure_lt_top (μ := volume))).ne
    calc
      Real.pi = ∫ _ in B s, (s⁻¹) ^ 2 ∂μ := by
        rw [setIntegral_const, hm, smul_eq_mul]
        field_simp
      _ ≤ _ := by
        apply integral_mono_ae hi hG.integrableOn
        filter_upwards [((μ.restrict (B s)).ae_ne (0 : ℂ)), ae_restrict_mem
          Metric.isOpen_ball.measurableSet] with z hne hz
        have hz' : ‖z‖ ≤ s := (mem_ball_zero_iff.mp hz).le
        change (s⁻¹) ^ 2 ≤ ‖z⁻¹‖ ^ 2
        rw [norm_inv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hs.le)
          ((inv_le_inv₀ hs (norm_pos_iff.mpr hne)).mpr hz') 2
  have hlt : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (∫ z in B s, G z ∂μ) < Real.pi :=
    hT.eventually (Iio_mem_nhds Real.pi_pos)
  have hfalse : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hpos, hsmall, hlt] with s hs hsr hlt'
    exact hlt'.not_ge (hlarge s hs hsr)
  exact hfalse.exists.choose_spec

end OMA.X_mo_426454

open OMA.X_mo_426454

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  refine ⟨fun z hz => ?_, not_memLp_inverse_ball⟩
  refine ⟨2 * z.re / normSq z, 2 * z.im / normSq z, ?_, ?_, ?_⟩
  · simpa using directional z 1 hz
  · simpa using directional z I hz
  · apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    apply Complex.ext
    · simp [Complex.mul_re, Complex.inv_re]
      ring
    · simp [Complex.mul_im, Complex.inv_im]
      ring
