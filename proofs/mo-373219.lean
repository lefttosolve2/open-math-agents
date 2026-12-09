import OMAStatements.S_mo_373219
import Mathlib

open OMA.S_mo_373219 Set MeasureTheory Complex

private noncomputable def r (t : ℝ) : ℂ := exp (t * I)
private lemma ra (s t : ℝ) : r (s+t) = r s * r t := by simp [r, add_mul, exp_add]
private noncomputable def o (t : ℝ) (p : S) : S :=
  ⟨(r t * p.1.1, r t * p.1.2), by simpa [norm_mul, r, norm_exp_ofReal_mul_I] using p.property⟩
private noncomputable def v (p : S) : ℂ × ℂ := (I * p.1.1, I * p.1.2)

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  refine ⟨v, o, 2 * Real.pi, by unfold v; fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · intro p h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [v, I_ne_zero] at h1 h2
    have hp := p.property
    simp [h1, h2] at hp
  · intro p
    simp [v, mul_re, mul_im]
    ring
  · unfold Function.uncurry o r
    fun_prop
  · intro p
    apply Subtype.ext
    simp [o, r]
  · intro s t p
    apply Subtype.ext
    simp [o, ra, mul_assoc]
  · intro t p
    have hd : HasDerivAt r (r t * I) t := by
      unfold r
      convert (((hasDerivAt_id ((t : ℂ))).mul_const I).cexp.comp_ofReal) using 1 <;> simp
    simpa [o, v, mul_left_comm, mul_comm, mul_assoc] using ((hd.mul_const p.1.1).prodMk (hd.mul_const p.1.2))
  · intro t p
    have h : r (2 * Real.pi) = 1 := by simp [r, exp_two_pi_mul_I]
    apply Subtype.ext
    simp only [o, ra, h, mul_one]
  · let A : Set S := {p | ‖p.1.1‖ < 1/2}
    let B : Set S := {p | 1/2 < ‖p.1.1‖}
    have hc : Continuous (fun p : S => ‖p.1.1‖) := by fun_prop
    have ha : IsOpen A := isOpen_lt hc continuous_const
    have hb : IsOpen B := isOpen_lt continuous_const hc
    refine ⟨A, ha.measurableSet, ?_, ?_⟩
    · intro t
      ext p
      simp [A, o, r, norm_exp_ofReal_mul_I]
    · intro μ inst
      have hnA : A.Nonempty := ⟨(⟨(0,1), by norm_num⟩ : S), by change ‖(0 : ℂ)‖ < 1/2; norm_num⟩
      have hnB : B.Nonempty := ⟨(⟨(1,0), by norm_num⟩ : S), by change 1/2 < ‖(1 : ℂ)‖; norm_num⟩
      have hsub : B ⊆ Aᶜ := by
        intro p hp
        change 1/2 < ‖p.1.1‖ at hp
        change ¬ ‖p.1.1‖ < 1/2
        exact not_lt.mpr hp.le
      exact ⟨ha.measure_ne_zero μ hnA, fun h0 => hb.measure_ne_zero μ hnB (measure_mono_null hsub h0)⟩
