import OMAStatements.S_mo_373219

open OMA.S_mo_373219 MeasureTheory Complex

private noncomputable def rot (t : ℝ) : ℂ := exp ((t : ℂ) * I)
private lemma rn (t : ℝ) : ‖rot t‖ = 1 := norm_exp_ofReal_mul_I t
private lemma rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by simp [rot, add_mul, exp_add]
private noncomputable def orbit (t : ℝ) (p : S) : S :=
  ⟨(rot t * p.val.1, rot t * p.val.2), by simpa [norm_mul, rn] using p.property⟩
private noncomputable def vel (p : S) : ℂ × ℂ := (I * p.val.1, I * p.val.2)

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  refine ⟨vel, orbit, 2 * Real.pi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · unfold vel
    fun_prop
  · intro p h
    simp [vel, Prod.ext_iff, I_ne_zero] at h
    have hp := p.property
    simp [h.1, h.2] at hp
  · intro p
    simp [vel, mul_re, mul_im]
    ring
  · unfold Function.uncurry orbit rot
    fun_prop
  · intro p
    apply Subtype.ext
    simp [orbit, rot]
  · intro s t p
    apply Subtype.ext
    simp [orbit, rot_add, mul_assoc]
  · intro t p
    have hd : HasDerivAt rot (rot t * I) t := by
      unfold rot
      convert (((hasDerivAt_id ((t : ℂ))).mul_const I).cexp.comp_ofReal) using 1 <;> simp
    simpa [orbit, vel, mul_left_comm, mul_comm, mul_assoc] using ((hd.mul_const p.val.1).prodMk (hd.mul_const p.val.2))
  · intro t p
    have h : rot (2 * Real.pi) = 1 := by simpa [rot] using exp_two_pi_mul_I
    apply Subtype.ext
    simp only [orbit, rot_add, h, mul_one]
  · let A : Set S := {p | ‖p.val.1‖ < 1/2}
    let B : Set S := {p | 1/2 < ‖p.val.1‖}
    have ha : IsOpen A := isOpen_lt (by fun_prop) continuous_const
    have hb : IsOpen B := isOpen_lt continuous_const (by fun_prop)
    refine ⟨A, ha.measurableSet, ?_, ?_⟩
    · intro t
      ext p
      simp [A, orbit, rn]
    · intro μ inst
      have hA : A.Nonempty := ⟨⟨(0,1), by norm_num⟩, by change ‖(0 : ℂ)‖ < 1/2; norm_num⟩
      have hB : B.Nonempty := ⟨⟨(1,0), by norm_num⟩, by change 1/2 < ‖(1 : ℂ)‖; norm_num⟩
      have hs : B ⊆ Aᶜ := by
        intro p hp
        simp only [B, Set.mem_setOf_eq] at hp
        simpa [A] using hp.le
      exact ⟨ha.measure_ne_zero μ hA, ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hb.measure_ne_zero μ hB)) (measure_mono hs))⟩
