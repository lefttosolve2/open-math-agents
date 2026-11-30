import OMAStatements.S_mo_461305
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_461305
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  let term (i : Fin n) (t : ℝ) := w i * Real.exp (-(v i : ℝ) * t ^ 2 / 2)
  have hform (t : ℝ) : charFun (mixture w v) t = ((∑ i, term i t : ℝ) : ℂ) := by
    have hi (i : Fin n) :
        Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (gaussianReal 0 (v i)) := by
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [charFun_apply_real, mixture,
      integral_finsetSum_measure (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i),
      ← charFun_apply_real, charFun_gaussianReal]
    simp only [term, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_sub, neg_mul, Complex.real_smul, neg_div]
  refine ⟨fun t => by rw [hform]; simp, ?_, ?_⟩
  · intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra! hn
      have hz : ∀ i, w i = 0 := fun i => le_antisymm (hn i) (hw i)
      simp [hz] at hsum
    change (charFun (mixture w v) b).re < (charFun (mixture w v) a).re
    rw [hform, hform, Complex.ofReal_re, Complex.ofReal_re]
    have hdec (i : Fin n) :
        Real.exp (-(v i : ℝ) * b ^ 2 / 2) < Real.exp (-(v i : ℝ) * a ^ 2 / 2) := by
      apply Real.exp_lt_exp.mpr
      have hvi : (0 : ℝ) < v i := by exact_mod_cast hv i
      have hs : a ^ 2 < b ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hs hvi]
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hdec i).le (hw i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hdec j) hj⟩
  · have hterm (i : Fin n) : Tendsto (term i) atTop (𝓝 0) := by
      have hvi : (0 : ℝ) < v i := by exact_mod_cast hv i
      have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by decide)
      have hneg := hpow.const_mul_atTop_of_neg (show -(v i : ℝ) / 2 < 0 by linarith)
      have he : (fun t : ℝ => -(v i : ℝ) * t ^ 2 / 2) =
          fun t => (-(v i : ℝ) / 2) * t ^ 2 := by ext t; ring
      have hh := (Real.tendsto_exp_atBot.comp (he ▸ hneg)).const_mul (w i)
      simpa [term, Function.comp_def] using hh
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hterm i)
    have hh : Tendsto (fun t : ℝ => ∑ i, term i t) atTop (𝓝 (0 : ℝ)) := by simpa using hs
    rw [show charFun (mixture w v) = fun t => ((∑ i, term i t : ℝ) : ℂ) from funext hform]
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hh)
