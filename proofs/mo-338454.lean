import OMAStatements.S_mo_338454

open MeasureTheory Set Filter
open scoped Topology

private lemma integrable_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
  have hreal : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hreal.mono' ?_ ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  · filter_upwards with t
    rw [Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]

private lemma integral_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z * (t : ℂ))) = 1 / z := by
  have hz_ne : z ≠ 0 := by
    intro h; subst h; simp at hz
  let f : ℝ → ℂ := fun t => -Complex.exp (-z * (t : ℂ)) / z
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      simpa using h
    have h := (hlin.cexp.neg).div_const z
    refine h.congr_deriv ?_
    rw [div_eq_iff hz_ne]; ring
  have htend : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖f t‖) = fun t : ℝ => Real.exp (-z.re * t) / ‖z‖ := by
      funext t
      dsimp [f]
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
    rw [hnorm]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-z.re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa using hexp.div_const ‖z‖
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrable_cexp_neg_mul hz) htend
  rw [hint]
  simp [f, neg_div]

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hrew : (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (1 - Complex.exp (-(t : ℂ)))) =
      fun t : ℝ => Complex.exp (-s * (t : ℂ)) - Complex.exp (-(s + 1) * (t : ℂ)) := by
    funext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  rw [hrew, integral_sub (integrable_cexp_neg_mul hs) (integrable_cexp_neg_mul hs1),
    integral_cexp_neg_mul hs, integral_cexp_neg_mul hs1]
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs
  have hs1_ne : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    linarith
  field_simp [hs_ne, hs1_ne]
  ring
