import OMAStatements.S_mo_373219

open OMA.S_mo_373219 Set MeasureTheory Complex

noncomputable def r (t : ℝ) : ℂ := exp (t * I)
lemma rn (t : ℝ) : ‖r t‖ = 1 := norm_exp_ofReal_mul_I t
noncomputable def o (t : ℝ) (p : S) : S :=
  ⟨(r t * p.val.1, r t * p.val.2), by simpa [norm_mul, rn] using p.property⟩
abbrev v (p : S) : ℂ × ℂ := (I * p.val.1, I * p.val.2)

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  refine ⟨v, o, 2 * Real.pi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · fun_prop
  · intro p h
    have hp := p.property
    simp [v, I_ne_zero] at h
    rw [h.1, h.2] at hp
    norm_num at hp
  · intro p
    simp [mul_re, mul_im]
    ring
  · unfold Function.uncurry o r
    fun_prop
  · intro p
    apply Subtype.ext
    simp [o, r]
  · intro s t p
    apply Subtype.ext
    simp [o, r, add_mul, exp_add, mul_assoc]
  · intro t p
    have hd : HasDerivAt r (r t * I) t := by
      unfold r
      convert (((hasDerivAt_id ((t : ℂ))).mul_const I).cexp.comp_ofReal) using 1 <;> simp
    simpa [o, mul_left_comm, mul_comm, mul_assoc] using ((hd.mul_const p.val.1).prodMk (hd.mul_const p.val.2))
  · intro t p
    apply Subtype.ext
    simp [o, r, add_mul, exp_add]
  · let A : Set S := {p | ‖p.val.1‖ < 1/2}
    let B : Set S := {p | 1/2 < ‖p.val.1‖}
    have hc : Continuous (fun p : S => ‖p.val.1‖) := by fun_prop
    have ha : IsOpen A := isOpen_lt hc continuous_const
    have hb : IsOpen B := isOpen_lt continuous_const hc
    refine ⟨A, ha.measurableSet, ?_, ?_⟩
    · intro t
      ext p
      simp [A, o, rn]
    · intro μ inst
      have hnA : A.Nonempty := ⟨⟨(0,1), by norm_num⟩, by change ‖(0 : ℂ)‖ < 1/2; norm_num⟩
      have hnB : B.Nonempty := ⟨⟨(1,0), by norm_num⟩, by change 1/2 < ‖(1 : ℂ)‖; norm_num⟩
      have hsub : B ⊆ Aᶜ := by
        intro p hp
        change 1/2 < ‖p.val.1‖ at hp
        exact not_lt.mpr hp.le
      exact ⟨ha.measure_ne_zero μ hnA, ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hb.measure_ne_zero μ hnB)) (measure_mono hsub))⟩
