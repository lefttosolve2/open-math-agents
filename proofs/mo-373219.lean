import OMAStatements.S_mo_373219
import Mathlib

open OMA.S_mo_373219 Set MeasureTheory Complex

private noncomputable def rot (t : ℝ) : ℂ := exp ((t : ℂ) * I)
private lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := norm_exp_ofReal_mul_I t
private noncomputable def orbit (t : ℝ) (p : S) : S :=
  ⟨(rot t * p.val.1, rot t * p.val.2), by simpa [norm_mul, rot_norm] using p.property⟩
private noncomputable def vel (p : S) : ℂ × ℂ := (I * p.val.1, I * p.val.2)

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  refine ⟨vel, orbit, 2 * Real.pi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · unfold vel
    fun_prop
  · intro p h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [vel, I_ne_zero] at h₁ h₂
    have := p.property
    simp_all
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
    simp [orbit, rot, add_mul, exp_add, mul_assoc]
  · intro t p
    have hd : HasDerivAt rot (rot t * I) t := by
      unfold rot
      convert (((hasDerivAt_id ((t : ℂ))).mul_const I).cexp.comp_ofReal) using 1 <;> simp
    simpa [orbit, vel, mul_left_comm, mul_comm, mul_assoc] using ((hd.mul_const p.val.1).prodMk (hd.mul_const p.val.2))
  · intro t p
    apply Subtype.ext
    simp [orbit, rot, add_mul, exp_add, exp_two_pi_mul_I]
  · let A : Set S := {p | ‖p.val.1‖ < 1/2}
    have ha : IsOpen A := isOpen_lt (by fun_prop : Continuous fun p : S => ‖p.val.1‖) continuous_const
    refine ⟨A, ha.measurableSet, ?_, ?_⟩
    · intro t
      ext p
      simp [A, orbit, rot_norm]
    · intro μ _
      have hn : A.Nonempty := ⟨⟨(0, 1), by norm_num⟩, by change ‖(0 : ℂ)‖ < 1/2; norm_num⟩
      have h₁ : 0 < μ A := ha.measure_pos μ hn
      have h₂ : 0 < μ Aᶜ :=
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun p : S => ‖p.val.1‖)).measure_pos μ
          ⟨⟨(1, 0), by norm_num⟩, by change 1/2 < ‖(1 : ℂ)‖; norm_num⟩).trans_le
          (measure_mono fun p hp => by
            simp only [A, mem_compl_iff, mem_setOf_eq] at hp ⊢
            linarith)
      exact ⟨h₁.ne', h₂.ne'⟩
