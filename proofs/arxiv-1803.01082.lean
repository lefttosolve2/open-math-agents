import OMAStatements.S_arxiv_1803_01082
import Mathlib

open MeasureTheory Set

namespace OMA.S_arxiv_1803_01082

theorem momInt (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (momentDensity r k) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), momentDensity r k x = (k.factorial : ℝ) / r ^ k := by
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), momentDensity r k x = r * (x ^ ((k + 1 : ℝ) - 1) * Real.exp (-(r * x))) := by
    intro x hx
    simp only [momentDensity, add_sub_cancel_right]
    rw [Real.rpow_natCast]
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := r)
      (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hr
    refine IntegrableOn.congr_fun (Integrable.const_mul this r) ?_ measurableSet_Ioi
    intro x hx
    simp only [momentDensity, Real.rpow_one, Real.rpow_natCast, neg_mul]
  · rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hr0 : r ≠ 0 := hr.ne'
    rw [one_div, inv_pow, pow_succ]
    field_simp

theorem momVal (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k = p * ((k.factorial : ℝ) / r ^ k) + (1 - p) * ((k.factorial : ℝ) / s ^ k) := by
  unfold moment
  rw [integral_add ((momInt r hr k).1.const_mul p) ((momInt s hs k).1.const_mul (1 - p)),
    integral_const_mul, integral_const_mul, (momInt r hr k).2, (momInt s hs k).2]

theorem mainP :
    let a : ℝ := (15 - 2 * Real.sqrt 2) / 31
    let b : ℝ := 2 * Real.sqrt 2
    let p : ℝ := (121 - 32 * Real.sqrt 2) / 257
    let c : ℝ := (3 - Real.sqrt 2) / 7
    let d : ℝ := Real.sqrt 2
    let q : ℝ := (7 - 4 * Real.sqrt 2) / 17
    let θ : ℝ := 1 / 5
    0 < θ ∧ θ < a ∧ θ < b ∧ θ < c ∧ θ < d ∧
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
    moment p a b 1 = 1 ∧ moment q c d 1 = 1 ∧
    moment p a b 2 = 4 ∧ moment q c d 2 = 4 ∧
    rateFormula θ a b ≠ rateFormula θ c d := by
  intro a b p c d q θ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := Real.sqrt 2 with hsdef
  have s2 : s ^ 2 = 2 := by rw [sq]; exact h2
  have s3 : s ^ 3 = 2 * s := by rw [pow_succ, s2]
  have s4 : s ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2]; norm_num
  have s5 : s ^ 5 = 4 * s := by rw [pow_succ, s4]
  have s6 : s ^ 6 = 8 := by rw [show s ^ 6 = s ^ 4 * s ^ 2 by ring, s4, s2]; norm_num
  have ha : 0 < a := by simp only [a]; linarith
  have hb : 0 < b := by simp only [b]; linarith
  have hc : 0 < c := by simp only [c]; linarith
  have hd : 0 < d := by simp only [d]; linarith
  have ia : 1 / a = (15 + 2 * s) / 7 := by
    simp only [a]; rw [one_div_div, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [h2, s2]
  have ib : 1 / b = s / 4 := by
    simp only [b]; rw [div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [h2, s2]
  have ic : 1 / c = 3 + s := by
    simp only [c]; rw [one_div_div, div_eq_iff (by linarith)]; nlinarith [h2, s2]
  have id' : 1 / d = s / 2 := by
    simp only [d]; rw [div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [h2, s2]
  have e2 : ∀ x : ℝ, (2 : ℝ) / x ^ 2 = 2 * (1 / x) ^ 2 := fun x => by ring
  refine ⟨by norm_num [θ], by simp only [θ, a]; linarith, by simp only [θ, b]; linarith,
    by simp only [θ, c]; linarith, by simp only [θ, d]; linarith,
    by simp only [p]; linarith, by simp only [p]; linarith,
    by simp only [q]; linarith, by simp only [q]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [momVal p a b ha hb 1]
    simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    rw [ia, ib]; simp only [p]; nlinarith [h2, s2]
  · rw [momVal q c d hc hd 1]
    simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    rw [ic, id']; simp only [q]; nlinarith [h2, s2]
  · rw [momVal p a b ha hb 2]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    rw [e2, e2, ia, ib]; simp only [p]; nlinarith [h2, s2, s3, s4]
  · rw [momVal q c d hc hd 2]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    rw [e2, e2, ic, id']; simp only [q]; nlinarith [h2, s2, s3, s4]
  · have hden1 : 0 < θ + a + b - 1 := by simp only [θ, a, b]; linarith
    have hden2 : 0 < θ + c + d - 1 := by simp only [θ, c, d]; linarith
    have r1 : rateFormula θ a b < 58 / 1000 := by
      unfold rateFormula
      rw [div_lt_iff₀ (by positivity)]
      simp only [θ, a, b] at hden1 ⊢
      nlinarith [h2]
    have r2 : 58 / 1000 < rateFormula θ c d := by
      unfold rateFormula
      rw [lt_div_iff₀ (by positivity)]
      simp only [θ, c, d] at hden2 ⊢
      nlinarith [h2]
    linarith


end OMA.S_arxiv_1803_01082

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main :=
  @OMA.S_arxiv_1803_01082.mainP
