import OMAStatements.S_mo_309687

open MeasureTheory Complex

namespace OMA.MO309687

open OMA.S_mo_309687

private theorem witness_ne_zero (z : Torus) : witness z ≠ 0 := by
  intro h
  have he : Complex.I * ((z.1 : ℂ) + (z.2 : ℂ)) = -3 := by
    unfold witness at h
    linear_combination h
  have hle := norm_add_le (z.1 : ℂ) (z.2 : ℂ)
  rw [Circle.norm_coe, Circle.norm_coe] at hle
  have hm := congrArg norm he
  simp only [norm_mul, norm_I, one_mul, norm_neg, norm_ofNat] at hm
  linarith

private theorem log_cont : Continuous logarithm := by
  unfold logarithm
  have hc : Continuous witness := by unfold witness; fun_prop
  exact hc.norm.log (fun z => norm_ne_zero_iff.mpr (witness_ne_zero z))

private def circleI : Circle := ⟨Complex.I, by
  change Complex.I ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right, Complex.norm_I]⟩

private theorem witness_I : witness (circleI, circleI) = 1 := by
  change 3 + Complex.I * (Complex.I + Complex.I) = 1
  rw [mul_add, I_mul_I]
  ring

private theorem witness_inv_I : witness ((circleI, circleI) : Torus)⁻¹ = 5 := by
  change 3 + Complex.I * ((circleI⁻¹ : Circle) + (circleI⁻¹ : Circle) : ℂ) = 5
  simp only [Circle.coe_inv_eq_conj, show (circleI : ℂ) = Complex.I from rfl, conj_I]
  rw [mul_add, mul_neg, I_mul_I]
  ring

theorem gap :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ P : C(Torus, ℝ), (∀ z : Torus, P z⁻¹ = P z) →
        (∀ z : Torus, logarithm z ≤ P z) →
        (∫ z, logarithm z ∂torusHaar) + δ ≤ ∫ z, P z ∂torusHaar := by
  let upper : Torus → ℝ := fun z => max (logarithm z) (logarithm z⁻¹)
  have hu : Continuous upper := log_cont.max (log_cont.comp continuous_inv)
  have hg : Continuous (fun z => upper z - logarithm z) := hu.sub log_cont
  have hpos (z : Torus) : 0 ≤ upper z - logarithm z := sub_nonneg.mpr (le_max_left _ _)
  have hs : upper (circleI, circleI) - logarithm (circleI, circleI) ≠ 0 := by
    change max (Real.log ‖witness (circleI, circleI)‖)
      (Real.log ‖witness ((circleI, circleI) : Torus)⁻¹‖) -
        Real.log ‖witness (circleI, circleI)‖ ≠ 0
    rw [witness_I, witness_inv_I, norm_one, norm_ofNat, Real.log_one, sub_zero,
      max_eq_right (Real.log_nonneg (by norm_num))]
    exact (Real.log_pos (by norm_num)).ne'
  have hi (f : Torus → ℝ) (h : Continuous f) : Integrable f torusHaar :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ z, upper z - logarithm z ∂torusHaar, ?_, ?_⟩
  · exact hg.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hpos hs
  · intro P hP hd
    rw [integral_sub (hi _ hu) (hi _ log_cont)]
    have hb : (∫ z, upper z ∂torusHaar) ≤ ∫ z, P z ∂torusHaar :=
      integral_mono (hi _ hu) (hi _ P.continuous) (fun z =>
        max_le (hd z) ((hd z⁻¹).trans_eq (hP z)))
    linarith

end OMA.MO309687

theorem OMA.solution : type_of% @OMA.S_mo_309687.main := by
  obtain ⟨δ, hδ, h⟩ := OMA.MO309687.gap
  exact ⟨δ, hδ, fun _ _ P _ => h P⟩
