import OMAStatements.S_mo_461305
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_461305
open scoped ENNReal NNReal Topology

theorem OMA.cf461305 {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (mixture w v) t
      = ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
  unfold mixture
  rw [charFun_apply_real]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I))
        (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
    intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp]
    simp
  rw [integral_finsetSum_measure hint]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal,
    ENNReal.toReal_ofReal (hw i), Complex.real_smul]
  congr 2
  simp

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  have hcf := fun t => OMA.cf461305 w v hw t
  refine ⟨fun t => by rw [hcf]; exact Complex.ofReal_im _, ?_, ?_⟩
  · intro s hs t ht hst
    show (charFun (mixture w v) t).re < (charFun (mixture w v) s).re
    rw [hcf, hcf, Complex.ofReal_re, Complex.ofReal_re]
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < w i := by
      by_contra hcon
      have hall : ∀ i, w i ≤ 0 := fun i => not_lt.1 (fun h => hcon ⟨i, h⟩)
      have hle : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => hall i)
      linarith
    have hs0 : (0 : ℝ) < s := hs
    have hsq : s ^ 2 < t ^ 2 := by nlinarith
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.exp_le_exp.2
      have hvi : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hv i
      nlinarith
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      apply mul_lt_mul_of_pos_left _ hi0
      apply Real.exp_lt_exp.2
      have hvi : (0 : ℝ) < (v i0 : ℝ) := by exact_mod_cast hv i0
      nlinarith
  · have hfun : charFun (mixture w v)
        = fun t : ℝ => ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) :=
      funext hcf
    rw [hfun, ← Complex.ofReal_zero]
    apply (Complex.continuous_ofReal.tendsto 0).comp
    have h0 : (0 : ℝ) = ∑ i : Fin n, w i * 0 := by simp
    rw [h0]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply Real.tendsto_exp_atBot.comp
    have hvi : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hv i
    have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have h2 := h1.const_mul_atTop (show (0 : ℝ) < (v i : ℝ) / 2 by positivity)
    have h3 := tendsto_neg_atTop_atBot.comp h2
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply]
    ring
