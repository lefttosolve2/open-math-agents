import OMAStatements.S_arxiv_1803_01082

open MeasureTheory Set

namespace OMA.S_arxiv_1803_01082

lemma momentDensity_integrableOn {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (momentDensity r k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg k)) (by norm_num) hr
  unfold IntegrableOn momentDensity
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using Integrable.const_mul h r

lemma integral_momentDensity {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), momentDensity r k x = (k.factorial : ℝ) / r ^ k := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ))
    (by norm_num) (neg_one_lt_zero.trans_le (Nat.cast_nonneg k)) hr
  simp only [div_one, mul_one, Real.rpow_neg hr.le, Real.rpow_add hr,
    Real.rpow_natCast, Real.rpow_one, neg_mul, Real.Gamma_nat_eq_factorial] at h
  unfold momentDensity
  rw [integral_const_mul, h]
  field_simp [hr.ne']

lemma moment_eq_factorial {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : ℝ) (k : ℕ) :
    moment p r s k = p * ((k.factorial : ℝ) / r ^ k) +
      (1 - p) * ((k.factorial : ℝ) / s ^ k) := by
  unfold moment
  rw [integral_add (Integrable.const_mul (momentDensity_integrableOn hr k) p)
    (Integrable.const_mul (momentDensity_integrableOn hs k) (1 - p))]
  simp only [integral_const_mul, integral_momentDensity hr, integral_momentDensity hs]

end OMA.S_arxiv_1803_01082

open OMA.S_arxiv_1803_01082

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsqrt]
  have hsqrt_fourth : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsqrt]
    norm_num
  have hsqrt_lower : (1414 / 1000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsqrt_upper : Real.sqrt 2 < (1415 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hθ : 0 < θ := by dsimp only [θ]; norm_num
  have ha : θ < a := by dsimp only [θ, a]; linarith only [hsqrt_upper]
  have hb : θ < b := by dsimp only [θ, b]; linarith only [hsqrt_lower]
  have hc : θ < c := by dsimp only [θ, c]; linarith only [hsqrt_upper]
  have hd : θ < d := by dsimp only [θ, d]; linarith only [hsqrt_lower]
  have hp_pos : 0 < p := by dsimp only [p]; linarith only [hsqrt_upper]
  have hp_lt : p < 1 := by dsimp only [p]; linarith only [hsqrt_lower]
  have hq_pos : 0 < q := by dsimp only [q]; linarith only [hsqrt_upper]
  have hq_lt : q < 1 := by dsimp only [q]; linarith only [hsqrt_lower]
  have ha_pos := hθ.trans ha
  have hb_pos := hθ.trans hb
  have hc_pos := hθ.trans hc
  have hd_pos := hθ.trans hd
  refine ⟨hθ, ha, hb, hc, hd, hp_pos, hp_lt, hq_pos, hq_lt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [moment_eq_factorial ha_pos hb_pos]
    norm_num only [Nat.factorial_one, Nat.cast_one, pow_one]
    field_simp [ha_pos.ne', hb_pos.ne']
    dsimp only [a, b, p]
    nlinarith only [hsqrt]
  · rw [moment_eq_factorial hc_pos hd_pos]
    norm_num only [Nat.factorial_one, Nat.cast_one, pow_one]
    field_simp [hc_pos.ne', hd_pos.ne']
    dsimp only [c, d, q]
    nlinarith only [hsqrt]
  · rw [moment_eq_factorial ha_pos hb_pos]
    norm_num only [Nat.factorial_two, Nat.cast_ofNat]
    field_simp [ha_pos.ne', hb_pos.ne']
    dsimp only [a, b, p]
    nlinarith only [hsqrt, hsqrt_cube, hsqrt_fourth]
  · rw [moment_eq_factorial hc_pos hd_pos]
    norm_num only [Nat.factorial_two, Nat.cast_ofNat]
    field_simp [hc_pos.ne', hd_pos.ne']
    dsimp only [c, d, q]
    nlinarith only [hsqrt, hsqrt_cube, hsqrt_fourth]
  · have hab_den : 0 < 2 * (θ + a + b - 1) := by
      dsimp only [θ, b]
      linarith only [ha_pos, hsqrt_lower]
    have hcd_den : 0 < 2 * (θ + c + d - 1) := by
      dsimp only [θ, d]
      linarith only [hc_pos, hsqrt_lower]
    have hab : rateFormula θ a b < 3 / 50 := by
      unfold rateFormula
      apply (div_lt_iff₀ hab_den).2
      dsimp only [θ, a, b]
      nlinarith only [hsqrt, hsqrt_lower, hsqrt_upper]
    have hcd : 3 / 50 < rateFormula θ c d := by
      unfold rateFormula
      apply (lt_div_iff₀ hcd_den).2
      dsimp only [θ, c, d]
      nlinarith only [hsqrt, hsqrt_lower, hsqrt_upper]
    exact (hab.trans hcd).ne
