import OMAStatements.S_arxiv_1803_01082

open OMA.S_arxiv_1803_01082

namespace OMA.P_arxiv_1803_01082

open MeasureTheory Set

lemma int_md (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∫ x in Ioi (0:ℝ), momentDensity r k x = (k.factorial : ℝ) * (r⁻¹) ^ k := by
  unfold momentDensity
  rw [integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ) + 1) (by positivity) hr
  have e : ∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x)) =
      ∫ t in Ioi (0:ℝ), t ^ ((k:ℝ) + 1 - 1) * Real.exp (-(r * t)) := by
    congr 1
    funext x
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [e, h, Real.Gamma_nat_eq_factorial, Real.rpow_add_one (by positivity), Real.rpow_natCast,
    one_div]
  field_simp

lemma integrable_md (r : ℝ) (hr : 0 < r) (k : ℕ) :
    Integrable (momentDensity r k) (volume.restrict (Ioi (0:ℝ))) := by
  by_contra h
  have h1 := integral_undef h
  rw [int_md r hr k] at h1
  have h2 : (k.factorial : ℝ) * (r⁻¹) ^ k ≠ 0 := by positivity
  exact h2 h1

lemma moment_eq (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k = p * ((k.factorial : ℝ) * (r⁻¹) ^ k) +
      (1 - p) * ((k.factorial : ℝ) * (s⁻¹) ^ k) := by
  unfold moment
  rw [integral_add ((integrable_md r hr k).const_mul p) ((integrable_md s hs k).const_mul (1 - p)),
    integral_const_mul, integral_const_mul, int_md r hr, int_md s hs]

end OMA.P_arxiv_1803_01082

open OMA.P_arxiv_1803_01082 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  dsimp only
  generalize Real.sqrt 2 = w at hw2 hw0 ⊢
  have hlo : 1.414 < w := by nlinarith
  have hhi : w < 1.415 := by nlinarith
  have h3 : w ^ 3 = 2 * w := by linear_combination w * hw2
  have ha : 0 < (15 - 2 * w) / 31 := by linarith
  have hb : 0 < 2 * w := by linarith
  have hc : 0 < (3 - w) / 7 := by linarith
  have hd : 0 < w := by linarith
  have ia : ((15 - 2 * w) / 31)⁻¹ = (15 + 2 * w) / 7 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-4 / 217) * hw2)
  have ib : (2 * w)⁻¹ = w / 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2) * hw2)
  have ic : ((3 - w) / 7)⁻¹ = 3 + w :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 7) * hw2)
  have id' : w⁻¹ = w / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2) * hw2)
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [moment_eq _ _ _ ha hb, ia, ib]
    simp only [Nat.factorial]
    push_cast
    linear_combination (-8 / 1799) * hw2
  · rw [moment_eq _ _ _ hc hd, ic, id']
    simp only [Nat.factorial]
    push_cast
    linear_combination (-2 / 17) * hw2
  · rw [moment_eq _ _ _ ha hb, ia, ib]
    simp only [Nat.factorial]
    push_cast
    linear_combination (-(2039 + 60 * w) / 12593) * hw2
  · rw [moment_eq _ _ _ hc hd, ic, id']
    simp only [Nat.factorial]
    push_cast
    linear_combination (-(29 + 6 * w) / 17) * hw2
  · apply ne_of_lt
    unfold rateFormula
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
