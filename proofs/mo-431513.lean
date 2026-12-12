import OMAStatements.S_mo_431513
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Bornology InnerProductSpace OMA.S_mo_431513
open scoped ComplexConjugate Topology

theorem OMA.solution : type_of% @OMA.S_mo_431513.main := by
  intro y hy
  have identity (x : ℂ) : ‖x*conj y-1‖^2 - ‖x-y‖^2 = (‖x‖^2-1)*(‖y‖^2-1) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im]
    ring
  have gap (x : ℂ) (hx : 1 < ‖x‖) : ‖x-y‖ < ‖x*conj y-1‖ := by
    have d := mul_pos (show 0 < ‖x‖^2-1 by nlinarith) (show 0 < ‖y‖^2-1 by nlinarith)
    nlinarith [identity x,norm_nonneg (x*conj y-1),norm_nonneg (x-y)]
  have harmonic (x : ℂ) (hx : 1 < ‖x‖) : HarmonicAt (fun z => corr z y) x :=
    AnalyticAt.harmonicAt_log_norm (f := fun z => z*conj y-1) (by fun_prop)
      (norm_pos_iff.mp ((norm_nonneg _).trans_lt (gap x hx)))
  have sym (x : ℂ) : G x y = G y x := by
    have eq : ‖x*conj y-1‖ = ‖y*conj x-1‖ := by
      rw [← Complex.norm_conj (x*conj y-1)]
      simp [mul_comm]
    unfold G corr
    rw [eq,norm_sub_rev x y]
  have lim : Tendsto (fun x => G x y) (cobounded ℂ) (𝓝 (Real.log ‖y‖)) := by
    have hi := tendsto_inv₀_cobounded (α := ℂ)
    have num := ((tendsto_const_nhds (x := conj y)).sub hi).norm.log
      (show ‖conj y-(0:ℂ)‖ ≠ 0 by simpa using (show ‖y‖ ≠ 0 by linarith))
    have den := ((tendsto_const_nhds (x := (1:ℂ))).sub (hi.mul_const y)).norm.log
      (by simp)
    have h := num.sub den
    simp only [sub_zero,Complex.norm_conj,zero_mul,norm_one,Real.log_one] at h
    apply h.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop ‖y‖)]
      with x hx
    have nz : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx)
    have xy : x ≠ y := fun he => hx.ne (congrArg norm he.symm)
    have hn := (norm_nonneg _).trans_lt (gap x (hy.trans hx))
    change Real.log ‖conj y-x⁻¹‖ - Real.log ‖1-x⁻¹*y‖ = G x y
    rw [show conj y-x⁻¹ = (x*conj y-1)/x by field_simp,
        show 1-x⁻¹*y = (x-y)/x by field_simp, norm_div,norm_div,
        Real.log_div hn.ne' (norm_ne_zero_iff.mpr nz),
        Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr xy)) (norm_ne_zero_iff.mpr nz)]
    unfold G corr
    ring
  refine ⟨harmonic,?_,?_,sym,lim,?_⟩
  · intro x hx
    have he : ‖x*conj y-1‖ = ‖x-y‖ := by
      have h := identity x
      rw [hx] at h
      nlinarith [norm_nonneg (x*conj y-1),norm_nonneg (x-y)]
    unfold G corr
    rw [he, sub_self]
  · intro x hx ne
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    exact ⟨(harmonic x hx).sub
      (AnalyticAt.harmonicAt_log_norm (f := fun z => z-y) (by fun_prop) (sub_ne_zero.mpr ne)),
      sub_pos.mpr (Real.log_lt_log hd (gap x hx))⟩
  · have h := Real.log_pos hy
    filter_upwards [lim.eventually (Ioo_mem_nhds (by linarith : Real.log ‖y‖/2 < Real.log ‖y‖)
      (by linarith : Real.log ‖y‖ < 2*Real.log ‖y‖))] with x hx
    rw [← sym]
    exact hx
