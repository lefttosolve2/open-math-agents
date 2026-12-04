import OMAStatements.S_arxiv_1803_01082

open MeasureTheory Set OMA.S_arxiv_1803_01082

namespace OMA.X_arxiv_1803_01082

lemma moment_eval (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k = p * ((k.factorial : ℝ) / r^k) +
      (1-p) * ((k.factorial : ℝ) / s^k) := by
  have integrable (a : ℝ) (ha : 0 < a) : IntegrableOn (momentDensity a k) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos ha
    change Integrable (fun x : ℝ => a*(x^k*Real.exp (-(a*x)))) (volume.restrict (Ioi 0))
    simpa [neg_mul, Real.rpow_natCast] using h.const_mul a
  have evaluate (a : ℝ) (ha : 0 < a) :
      (∫ x in Ioi (0 : ℝ), momentDensity a k x) = (k.factorial : ℝ) / a^k := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) ha
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial,
      Real.rpow_add (by positivity), Real.rpow_one] at h
    simp only [Real.rpow_natCast] at h
    simp only [momentDensity, integral_const_mul, h]
    field_simp
    rw [← mul_pow, one_div_mul_cancel ha.ne', one_pow]
  rw [moment, integral_add ((integrable r hr).const_mul p) ((integrable s hs).const_mul (1-p)),
    integral_const_mul, integral_const_mul, evaluate r hr, evaluate s hs]

end OMA.X_arxiv_1803_01082

open OMA.X_arxiv_1803_01082 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  dsimp only
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have lo := Real.sqrt_nonneg 2
  have lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  have gt : 1 < Real.sqrt 2 := by nlinarith
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rw [moment_eval _ _ _ (by linarith) (by linarith)]; norm_num [Nat.factorial]
    | unfold rateFormula
  all_goals field_simp (disch := linarith)
  all_goals grind only
