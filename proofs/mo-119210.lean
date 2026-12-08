import OMAStatements.S_mo_119210

/- Crux:
∀ x : ℝ, 2 ≤ x →
  OMA.S_mo_119210.logarithmicIntegralDifference 0 x =
    (Real.log (Real.log x / Real.log 2) : ℂ)
-/

open Filter OMA.S_mo_119210

private theorem zero_exponent_integral (x : ℝ) (hx : 2 ≤ x) :
    logarithmicIntegralDifference 0 x = (Real.log (Real.log x / Real.log 2) : ℂ) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [logarithmicIntegralDifference, zero_mul, Complex.exp_zero, one_div,
    ← Complex.ofReal_inv, intervalIntegral.integral_ofReal, integral_inv_of_pos htwo hlogx]

theorem OMA.solution : type_of% @OMA.S_mo_119210.main := by
  intro n _ s z _ hzns
  have hvalue (x : ℝ) (hx : 2 ≤ x) :
      signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ) := by
    rw [signedSummand, hzns, sub_self, zero_div, zero_exponent_integral x hx]
  refine ⟨hvalue, ?_⟩
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x / Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.atTop_div_const htwo)
  by_cases hz : z = 1
  · rw [if_pos hz]
    apply hlog.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [hvalue x hx]
    simp [summandSign, hz]
  · rw [if_neg hz]
    have hneg : Tendsto (fun x : ℝ ↦ -Real.log (Real.log x / Real.log 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hlog
    apply hneg.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [hvalue x hx]
    simp [summandSign, hz]
