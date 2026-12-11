import OMAStatements.S_mo_373219
import Mathlib

open OMA.S_mo_373219 Set MeasureTheory Complex

noncomputable def r (t : ℝ) : ℂ := exp ((t : ℂ) * I)
lemma rn (t : ℝ) : ‖r t‖ = 1 := norm_exp_ofReal_mul_I t
lemma ra (s t : ℝ) : r (s+t) = r s * r t := by simp [r, add_mul, exp_add]
noncomputable def o (t : ℝ) (p : S) : S :=
  ⟨(r t * p.val.1, r t * p.val.2), by simpa [norm_mul, rn] using p.property⟩
def w (p : S) : ℂ × ℂ := (I * p.val.1, I * p.val.2)

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  refine ⟨w, o, 2*Real.pi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · unfold w
    fun_prop
  · intro p h
    simp [w, Prod.mk_eq_zero, I_ne_zero] at h
    have h1 := p.property
    simp [h] at h1
  · intro p
    simp [w, mul_re, mul_im]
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
      convert (hasDerivAt_id (t : ℂ) |>.mul_const I |>.cexp.comp_ofReal) using 1 <;> simp
    simpa [o, w, mul_left_comm, mul_comm, mul_assoc] using
      (hd.mul_const p.val.1).prodMk (hd.mul_const p.val.2)
  · intro t p
    have h2 : r (2*Real.pi) = 1 := by simpa [r] using exp_two_pi_mul_I
    apply Subtype.ext
    simp only [o, ra, h2, mul_one]
  · let A := {p : S | ‖p.val.1‖ < 1/2}
    have ha : IsOpen A := isOpen_lt (by fun_prop) continuous_const
    refine ⟨A, ha.measurableSet, ?_, ?_⟩
    · intro t
      ext p
      simp [A, o, rn]
    · intro μ _
      have hb : IsOpen {p : S | 1/2 < ‖p.val.1‖} := isOpen_lt continuous_const (by fun_prop)
      exact ⟨ne_of_gt (ha.measure_pos μ ⟨⟨(0,1), by norm_num⟩, by show ‖(0:ℂ)‖ < 1/2; norm_num⟩),
        ne_of_gt ((hb.measure_pos μ ⟨⟨(1,0), by norm_num⟩, by show 1/2 < ‖(1:ℂ)‖; norm_num⟩).trans_le
          (measure_mono fun p hp => not_lt.mpr (Set.mem_setOf_eq.mp hp).le))⟩
