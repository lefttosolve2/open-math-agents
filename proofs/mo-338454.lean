import OMAStatements.S_mo_338454

namespace OMA.P_mo_338454

open OMA.S_mo_338454 MeasureTheory Set Filter Topology

theorem solution : ∀ (s : ℂ) (hs : 0 < s.re),
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      1 / (s * (s + 1)) := by
  intro s hs
  have hsne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hs1re : 0 < (s + 1).re := by simp; linarith
  have hs1ne : s + 1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs1re; linarith
  have hint_exp : ∀ (a : ℂ), 0 < a.re →
      (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-a * (t : ℂ))) = 1 / a := by
    intro a ha
    have hane : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; linarith
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Complex.exp (-a * (x : ℂ)) / a) (Complex.exp (-a * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -a * (x : ℂ)) (-a) t := by
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-a)
      exact ((h1.cexp.neg).div_const a).congr_deriv (by field_simp [hane])
    have htend : Tendsto (fun x : ℝ => -Complex.exp (-a * (x : ℂ)) / a) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun x : ℝ => ‖-Complex.exp (-a * (x : ℂ)) / a‖) =
          fun x : ℝ => Real.exp (-a.re * x) / ‖a‖ := by
        ext x
        rw [norm_div, norm_neg, Complex.norm_exp]
        simp [Complex.mul_re]
      rw [hnorm]
      have h1 : Tendsto (fun x : ℝ => -a.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).div_const ‖a‖
    have hint1 : IntegrableOn (fun t : ℝ => Complex.exp (-a * (t : ℂ))) (Ioi 0) := by
      have hre : IntegrableOn (fun t : ℝ => Real.exp (-a.re * t)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine hre.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htend
    rw [hval]; field_simp [hane]; simp
  have heq : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (1 - Complex.exp (-(t : ℂ)))) =
      fun t : ℝ => Complex.exp (-s * (t : ℂ)) - Complex.exp (-(s + 1) * (t : ℂ)) := by
    ext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  have hi1 : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hi2 : IntegrableOn (fun t : ℝ => Complex.exp (-(s + 1) * (t : ℂ))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -(s + 1).re < 0) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t; rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [heq, integral_sub hi1 hi2, hint_exp s hs, hint_exp (s + 1) hs1re]
  field_simp [hsne, hs1ne]
  ring

end OMA.P_mo_338454

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := OMA.P_mo_338454.solution
