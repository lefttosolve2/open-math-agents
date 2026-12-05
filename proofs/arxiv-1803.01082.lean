import OMAStatements.S_arxiv_1803_01082

open MeasureTheory Set

namespace OMA.Aux

lemma integrableOn_md (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (OMA.S_arxiv_1803_01082.momentDensity r k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k:ℝ)) (p := 1) (b := r)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hr
  have h2 := h.const_mul r
  have e : OMA.S_arxiv_1803_01082.momentDensity r k
      = fun x => r * (x ^ (k:ℝ) * Real.exp (-r * x ^ (1:ℝ))) := by
    funext x
    simp only [OMA.S_arxiv_1803_01082.momentDensity, Real.rpow_one, Real.rpow_natCast, neg_mul]
  rw [e]; exact h2

lemma integral_md (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∫ x in Ioi (0:ℝ), OMA.S_arxiv_1803_01082.momentDensity r k x = (1 / r) ^ k * k.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ) + 1) (r := r) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [Real.Gamma_nat_eq_factorial, show ((k:ℝ)+1) = ((k+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  unfold OMA.S_arxiv_1803_01082.momentDensity
  rw [integral_const_mul, h, pow_succ]
  field_simp

lemma moment_eq (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    OMA.S_arxiv_1803_01082.moment p r s k
      = p * ((1 / r) ^ k * k.factorial) + (1 - p) * ((1 / s) ^ k * k.factorial) := by
  unfold OMA.S_arxiv_1803_01082.moment
  rw [integral_add ((integrableOn_md r hr k).const_mul p) ((integrableOn_md s hs k).const_mul _),
    integral_const_mul, integral_const_mul, integral_md r hr, integral_md s hs]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, s2]
  have s4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2]; norm_num
  have s0 : 0 < Real.sqrt 2 := by positivity
  have s1 : Real.sqrt 2 < 1.5 := by nlinarith
  have s1' : 1.4 < Real.sqrt 2 := by nlinarith
  have n1 : (15 - 2 * Real.sqrt 2) ≠ 0 := by intro h; linarith
  have n2 : (3 - Real.sqrt 2) ≠ 0 := by intro h; linarith
  have n3 : Real.sqrt 2 ≠ 0 := s0.ne'
  have ha : 0 < a := by simp only [a]; linarith
  have hb : 0 < b := by simp only [b]; linarith
  have hc : 0 < c := by simp only [c]; linarith
  have hd : 0 < d := by simp only [d]; linarith
  have ia : 1 / a = (15 + 2 * Real.sqrt 2) / 7 := by
    simp only [a]; rw [one_div_div, div_eq_div_iff n1 (by norm_num)]; nlinarith
  have ib : 1 / b = Real.sqrt 2 / 4 := by
    simp only [b]; rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
  have ic : 1 / c = 3 + Real.sqrt 2 := by
    simp only [c]; rw [one_div_div, div_eq_iff n2]; nlinarith
  have id : 1 / d = Real.sqrt 2 / 2 := by
    simp only [d]; rw [div_eq_div_iff n3 (by norm_num)]; nlinarith
  refine ⟨by norm_num [θ], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, θ]; linarith
  · simp only [b, θ]; linarith
  · simp only [c, θ]; linarith
  · simp only [d, θ]; linarith
  · simp only [p]; linarith
  · simp only [p]; linarith
  · simp only [q]; linarith
  · simp only [q]; linarith
  · rw [OMA.Aux.moment_eq _ _ _ ha hb, ia, ib]
    simp only [p]
    norm_num [Nat.factorial]
    ring_nf
    linarith [s2, s3, s4]
  · rw [OMA.Aux.moment_eq _ _ _ hc hd, ic, id]
    simp only [q]
    norm_num [Nat.factorial]
    ring_nf
    linarith [s2, s3, s4]
  · rw [OMA.Aux.moment_eq _ _ _ ha hb, ia, ib]
    simp only [p]
    norm_num [Nat.factorial]
    ring_nf
    linarith [s2, s3, s4]
  · rw [OMA.Aux.moment_eq _ _ _ hc hd, ic, id]
    simp only [q]
    norm_num [Nat.factorial]
    ring_nf
    linarith [s2, s3, s4]
  · unfold OMA.S_arxiv_1803_01082.rateFormula
    simp only [a, b, c, d, θ]
    intro h
    have e1 : (0:ℝ) < 2 * (1 / 5 + (15 - 2 * √2) / 31 + 2 * √2 - 1) := by nlinarith
    have e2 : (0:ℝ) < 2 * (1 / 5 + (3 - √2) / 7 + √2 - 1) := by nlinarith
    rw [div_eq_div_iff e1.ne' e2.ne'] at h
    ring_nf at h
    nlinarith [s2, s3, s4]
