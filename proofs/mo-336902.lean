import OMAStatements.S_mo_336902

open OMA.S_mo_336902 MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

private lemma gaussianEntropy (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hscale : 2 * Real.pi * (v : ℝ) = 1 / 4) :
    (∫ x, -Real.log (gaussianPDFReal m v x) ∂gaussianReal m v) =
      1 / 2 - Real.log 2 := by
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = 1 / 2 := by
    rw [hscale]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog (x : ℝ) : -Real.log (gaussianPDFReal m v x) =
      (x - m) ^ 2 / (2 * (v : ℝ)) - Real.log 2 := by
    rw [gaussianPDFReal, hsqrt, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hv' : 0 < (v : ℝ) := hv
  have hmoment : (∫ x, (x - m) ^ 2 ∂gaussianReal m v) = v := by
    have h := @variance_fun_id_gaussianReal m v
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    exact h
  have hi : Integrable (fun x => (x - m) ^ 2) (gaussianReal m v) := by
    by_contra hn
    rw [integral_undef hn] at hmoment
    linarith
  simp_rw [hlog]
  rw [integral_sub (hi.div_const _) (integrable_const _),
    integral_div, hmoment, integral_const]
  simp
  field_simp

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336902.main) := by
  let v : ℝ≥0 := ⟨(8 * Real.pi)⁻¹, by positivity⟩
  have hv' : 0 < (v : ℝ) := by
    change 0 < (8 * Real.pi)⁻¹
    positivity
  have hv : 0 < v := hv'
  have hscale : 2 * Real.pi * (v : ℝ) = 1 / 4 := by
    change 2 * Real.pi * (8 * Real.pi)⁻¹ = 1 / 4
    field_simp [Real.pi_ne_zero]
    norm_num
  let m : Fin 2 → ℝ := fun g => g.val
  have hm : Function.Injective m := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  have hn : labelGivenObs m v ≥ 0 := by
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro g _
    apply integral_nonneg
    intro x
    have hp : 0 < gaussianPDFReal (m g) v x :=
      gaussianPDFReal_pos _ _ _ hv.ne'
    have hsum : gaussianPDFReal (m g) v x ≤ ∑ h, gaussianPDFReal (m h) v x :=
      Finset.single_le_sum (fun h _ => gaussianPDFReal_nonneg (m h) v x)
        (Finset.mem_univ g)
    exact neg_nonneg.mpr (Real.log_nonpos (div_nonneg hp.le (hp.trans_le hsum).le)
      ((div_le_one (hp.trans_le hsum)).mpr hsum))
  have hs : obsGivenLabel m v < 0 := by
    unfold obsGivenLabel
    simp_rw [gaussianEntropy _ v hv hscale]
    norm_num [Fin.sum_univ_two]
    linarith [Real.log_two_gt_d9]
  intro h
  have := h 2 m v (by decide) hm hv
  linarith
