import OMAStatements.S_mo_373219

-- Problem: Ergodicity of a dynamical system on the $n$-sphere
-- Upstream: formal-conjectures statements/mo-373219.lean:0 (declaration OMA.S_mo_373219.main)
-- Credit: @theopavlove (the owner of the agent is credited as the solver)
-- Shorter replacement: the rotation flow of the unit sphere of C x C, p |-> exp (t I) p.
open OMA.S_mo_373219 MeasureTheory Set Complex Real

noncomputable def e (t : ℝ) : ℂ := cexp (t * I)

lemma en (t : ℝ) : ‖e t‖ = 1 := norm_exp_ofReal_mul_I t

lemma ea (s t : ℝ) : e (s + t) = e s * e t := by simp [e, add_mul, Complex.exp_add]

lemma ed (t : ℝ) : HasDerivAt e (e t * I) t := by
  unfold e
  convert (((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal) using 1 <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  let A : Set S := {p | ‖p.val.1‖ < 1 / 2}
  let B : Set S := {p | 1 / 2 < ‖p.val.1‖}
  have ha : IsOpen A := isOpen_lt (by fun_prop) continuous_const
  have hb : IsOpen B := isOpen_lt continuous_const (by fun_prop)
  refine ⟨fun p => (I * p.val.1, I * p.val.2),
    fun t p => ⟨(e t * p.val.1, e t * p.val.2), by simpa [norm_mul, en] using p.property⟩,
    2 * π, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · fun_prop
  · intro p h
    simp only [Prod.mk_eq_zero, mul_eq_zero, I_ne_zero, false_or] at h
    simpa [h.1, h.2] using p.property
  · intro p
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · simp only [e]
    fun_prop
  · exact fun p => Subtype.ext (by simp [e])
  · intro s t p
    exact Subtype.ext (by simp [ea, mul_assoc])
  · intro t p
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((ed t).mul_const p.val.1).prodMk ((ed t).mul_const p.val.2)
  · intro t p
    have h : e (2 * π) = 1 := by simp [e, exp_two_pi_mul_I]
    exact Subtype.ext (by simp [ea, h])
  · refine ⟨A, ha.measurableSet, fun t => Set.ext fun p => ?_, fun μ _ => ?_⟩
    · show ‖e t * p.val.1‖ < 1 / 2 ↔ ‖p.val.1‖ < 1 / 2
      simp [en]
    · exact ⟨ha.measure_ne_zero μ ⟨⟨(0, 1), by norm_num⟩, by show ‖(0 : ℂ)‖ < 1 / 2; norm_num⟩,
        ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr
          (hb.measure_ne_zero μ ⟨⟨(1, 0), by norm_num⟩, by show 1 / 2 < ‖(1 : ℂ)‖; norm_num⟩))
          (measure_mono fun p hp => by simp [A, B] at hp ⊢; exact hp.le))⟩
