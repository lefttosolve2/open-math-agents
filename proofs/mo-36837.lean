import OMAStatements.S_mo_36837
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set OMA.S_mo_36837
open scoped ENNReal Topology

private theorem first (z : ℂ) (x : ℝ) :
    HasDerivAt (mode z) (z * mode z x) x := by
  have he : HasDerivAt (fun t : ℂ => Complex.exp (z*t))
      (Complex.exp (z*x)*z) (x:ℂ) := by
    simpa using ((hasDerivAt_id' (x:ℂ)).const_mul z).cexp
  rw [mul_comm]
  exact he.comp_ofReal

private theorem second (z : ℂ) (x : ℝ) : deriv (deriv (mode z)) x = z^2 * mode z x := by
  have h : deriv (mode z) = fun t => z * mode z t := funext fun t => (first z t).deriv
  rw [h, ((first z x).const_mul z).deriv, sq, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_36837.main := by
  refine ⟨?_,?_,?_⟩
  · intro n z
    have e : mode z 1 = Complex.exp 1 * mode z 0 := by
      simp [mode, z, rate, Complex.exp_add, phase, Complex.exp_int_mul_two_pi_mul_I]
    refine ⟨e,?_,second z,fun t => (first _ _).deriv,?_⟩
    · rw [(first _ _).deriv, (first _ _).deriv, e]
      ring
    · intro t
      rw [second, neg_sq]
  · simp [rate, phase, sq, Complex.mul_im, Complex.mul_re]
    <;> linarith [Real.pi_pos]
  · intro h f hf
    let g := fun x : ℝ => Complex.exp (-(x:ℂ)) * f x
    have hg : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
      apply hf.of_le_mul (c := 1)
      · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (-(x:ℂ)))).measurable
          |>.aestronglyMeasurable.mul hf.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        unfold g
        rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))
          (norm_nonneg _)
    obtain ⟨c,hc⟩ := h g hg
    refine ⟨c,?_⟩
    have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp 1)) hc
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) ?_
    intro S
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hmode (n : ℤ) : mode (rate n) x =
        Complex.exp x * mode (phase n) x := by
      rw [mode, rate, add_mul, one_mul, Complex.exp_add, mode]
    have eq : f x - ∑ n ∈ S, c n * mode (rate n) x =
        Complex.exp x * (g x - ∑ n ∈ S, c n * mode (phase n) x) := by
      rw [mul_sub, Finset.mul_sum]
      have hfg : Complex.exp x * g x = f x := by
        unfold g
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hfg]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hmode]
      ring
    rw [eq, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (norm_nonneg _)
