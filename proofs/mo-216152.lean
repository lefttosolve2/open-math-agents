import OMAStatements.S_mo_216152
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let b := Real.exp (-c * Real.log a)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨fun x => b * Real.exp (-(b * x)), ?_, ?_⟩
  · refine ⟨by fun_prop, fun x _ => (mul_pos hb (Real.exp_pos _)).le, ?_, ?_⟩
    · simpa only [IntegrableOn, neg_mul] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b
    · simp_rw [← neg_mul]
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
      simp [hb.ne']
  · intro s hs
    let g : ℝ → ℂ := fun x => ↑(Real.exp (-x))
    have hg : MellinConvergent g s := by
      simpa [MellinConvergent, g, smul_eq_mul, mul_comm, Complex.ofReal_exp] using Complex.GammaIntegral_convergent hs
    have hm : mellin g s = Complex.Gamma s := by
      rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
    simp only [Complex.ofReal_mul]
    change MellinConvergent (fun x => (b : ℂ) • g (b * x)) s ∧ mellin (fun x => (b : ℂ) • g (b * x)) s = _
    refine ⟨((MellinConvergent.comp_mul_left hb).mpr hg).const_smul (b : ℂ), ?_⟩
    rw [mellin_const_smul, mellin_comp_mul_left g s hb, hm]
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_log hb.le, ← Complex.ofReal_log ha.le]
    simp only [b, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    ring
