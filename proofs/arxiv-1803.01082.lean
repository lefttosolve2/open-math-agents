import OMAStatements.S_arxiv_1803_01082
import Mathlib
open MeasureTheory Set OMA.S_arxiv_1803_01082
namespace Work
lemma base (r : ℝ) (k : ℕ) (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), x^k * Real.exp (-(r*x))) =
      (1/r)^(k+1) * (k.factorial:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((k+1:ℕ):ℝ)) (r := r) (by positivity) hr
  have hk : ((k+1:ℕ):ℝ) - 1 = (k:ℝ) := by push_cast; ring
  rw [hk] at h
  simp only [Real.rpow_natCast] at h
  simpa only [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] using h
lemma base_int (r : ℝ) (k : ℕ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x^k * Real.exp (-(r*x))) (Ioi 0) := by
  by_contra h
  have he := base r k hr
  rw [integral_undef h] at he
  have hp : 0 < (1/r)^(k+1) * (k.factorial:ℝ) := by positivity
  linarith
lemma density (r : ℝ) (k : ℕ) (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), momentDensity r k x) = (k.factorial:ℝ)/r^k := by
  unfold momentDensity
  rw [integral_const_mul, base r k hr]
  simp only [div_pow, one_pow, pow_succ]
  field_simp [ne_of_gt hr]
  <;> ring
lemma moment_eval (p r s : ℝ) (k : ℕ) (hr : 0 < r) (hs : 0 < s) :
    moment p r s k = p * ((k.factorial:ℝ)/r^k) + (1-p) * ((k.factorial:ℝ)/s^k) := by
  have hi : IntegrableOn (momentDensity r k) (Ioi 0) := (base_int r k hr).const_mul r
  have hj : IntegrableOn (momentDensity s k) (Ioi 0) := (base_int s k hs).const_mul s
  unfold moment
  rw [integral_add (hi.const_mul p) (hj.const_mul (1-p)), integral_const_mul,
    integral_const_mul, density r k hr, density s k hs]
end Work
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  dsimp
  have hz := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hl : 1 < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < 3/2 := by nlinarith
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc _ = Real.sqrt 2 * (Real.sqrt 2)^2 := by ring
         _ = _ := by rw [hz]; ring
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    calc _ = ((Real.sqrt 2)^2)^2 := by ring
         _ = 4 := by rw [hz]; norm_num
  have ha : 0 < (15 - 2 * Real.sqrt 2) / 31 := by linarith
  have hb : 0 < 2 * Real.sqrt 2 := by positivity
  have hc : 0 < (3 - Real.sqrt 2) / 7 := by linarith
  have hd : 0 < Real.sqrt 2 := by linarith
  have ha0 := ne_of_gt ha
  have hb0 := ne_of_gt hb
  have hc0 := ne_of_gt hc
  have hd0 := ne_of_gt hd
  have hA : 15 - 2 * Real.sqrt 2 ≠ 0 := by linarith
  have hA' : 15 - Real.sqrt 2 * 2 ≠ 0 := by linarith
  have hC : 3 - Real.sqrt 2 ≠ 0 := by linarith
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Work.moment_eval _ _ _ 1 ha hb]
    norm_num
    field_simp [hA, hA', hC, hd0]
    nlinarith only [hz, h3, h4]
  · rw [Work.moment_eval _ _ _ 1 hc hd]
    norm_num
    field_simp [hA, hA', hC, hd0]
    nlinarith only [hz, h3, h4]
  · rw [Work.moment_eval _ _ _ 2 ha hb]
    norm_num
    field_simp [hA, hA', hC, hd0]
    nlinarith only [hz, h3, h4]
  · rw [Work.moment_eval _ _ _ 2 hc hd]
    norm_num
    field_simp [hA, hA', hC, hd0]
    nlinarith only [hz, h3, h4]
  · unfold OMA.S_arxiv_1803_01082.rateFormula
    have he : 0 < 2 * ((1:ℝ)/5 + (15-2*Real.sqrt 2)/31 + 2*Real.sqrt 2 - 1) := by linarith
    have hf : 0 < 2 * ((1:ℝ)/5 + (3-Real.sqrt 2)/7 + Real.sqrt 2 - 1) := by linarith
    intro h
    have hh := (div_eq_div_iff (ne_of_gt he) (ne_of_gt hf)).mp h
    nlinarith only [hz, h3, h4, hh, hl]
