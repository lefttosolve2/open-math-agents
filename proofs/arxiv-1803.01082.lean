import OMAStatements.S_arxiv_1803_01082
import Mathlib

open MeasureTheory Set

namespace OMA.S_arxiv_1803_01082

lemma aux_int (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x))) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  have h1 : (∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x)))
      = ∫ x in Ioi (0:ℝ), x ^ ((k:ℝ) + 1 - 1) * Real.exp (-(r * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [Real.rpow_natCast]
  rw [h1, key, Real.Gamma_nat_eq_factorial]
  have h2 : (1 / r) ^ ((k:ℝ) + 1) = (1 / r) ^ (k + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [h2, one_div, inv_pow]
  field_simp

lemma aux_integrable (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(r * x))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [aux_int k hr]
  positivity

lemma moment_eq (p : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k = p * (r * ((k.factorial : ℝ) / r ^ (k + 1)))
      + (1 - p) * (s * ((k.factorial : ℝ) / s ^ (k + 1))) := by
  unfold moment momentDensity
  have h1 : IntegrableOn (fun x : ℝ => p * (r * (x ^ k * Real.exp (-(r * x))))) (Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul (aux_integrable k hr) r) p
  have h2 : IntegrableOn (fun x : ℝ => (1 - p) * (s * (x ^ k * Real.exp (-(s * x))))) (Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul (aux_integrable k hs) s) (1 - p)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, aux_int k hr, aux_int k hs]

lemma moment_one (p : ℝ) {r s ri si : ℝ} (hr : 0 < r) (hs : 0 < s) (hri : r * ri = 1)
    (hsi : s * si = 1) : moment p r s 1 = p * ri + (1 - p) * si := by
  rw [moment_eq p hr hs]
  have h1 : ri = 1 / r := by field_simp; linarith
  have h2 : si = 1 / s := by field_simp; linarith
  rw [h1, h2]
  simp only [Nat.factorial]
  push_cast
  field_simp

lemma moment_two (p : ℝ) {r s ri si : ℝ} (hr : 0 < r) (hs : 0 < s) (hri : r * ri = 1)
    (hsi : s * si = 1) : moment p r s 2 = 2 * p * ri ^ 2 + 2 * (1 - p) * si ^ 2 := by
  rw [moment_eq p hr hs]
  have h1 : ri = 1 / r := by field_simp; linarith
  have h2 : si = 1 / s := by field_simp; linarith
  rw [h1, h2]
  simp only [Nat.factorial]
  push_cast
  field_simp

lemma core (t a b p c d q θ : ℝ) (ht : t ^ 2 = 2) (hlo : 1.414 < t) (hhi : t < 1.415)
    (ha : a = (15 - 2 * t) / 31) (hb : b = 2 * t) (hp : p = (121 - 32 * t) / 257)
    (hc : c = (3 - t) / 7) (hd : d = t) (hq : q = (7 - 4 * t) / 17) (hθ : θ = 1 / 5) :
    0 < θ ∧ θ < a ∧ θ < b ∧ θ < c ∧ θ < d ∧
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
    moment p a b 1 = 1 ∧ moment q c d 1 = 1 ∧
    moment p a b 2 = 4 ∧ moment q c d 2 = 4 ∧
    rateFormula θ a b ≠ rateFormula θ c d := by
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have hcpos : 0 < c := by linarith
  have hdpos : 0 < d := by linarith
  have hai : a * ((15 + 2 * t) / 7) = 1 := by rw [ha]; linear_combination (-4 / 217) * ht
  have hbi : b * (t / 4) = 1 := by rw [hb]; linear_combination (1 / 2) * ht
  have hci : c * (3 + t) = 1 := by rw [hc]; linear_combination (-1 / 7) * ht
  have hdi : d * (t / 2) = 1 := by rw [hd]; linear_combination (1 / 2) * ht
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [moment_one p hapos hbpos hai hbi, hp]
    linear_combination (-8 / 1799) * ht
  · rw [moment_one q hcpos hdpos hci hdi, hq]
    linear_combination (-2 / 17) * ht
  · rw [moment_two p hapos hbpos hai hbi, hp]
    linear_combination (-2039 / 12593 - 60 / 12593 * t) * ht
  · rw [moment_two q hcpos hdpos hci hdi, hq]
    linear_combination (-29 / 17 - 6 / 17 * t) * ht
  · have hden1 : 0 < 2 * (θ + a + b - 1) := by linarith
    have hden2 : 0 < 2 * (θ + c + d - 1) := by linarith
    have h1 : rateFormula θ a b < 0.058 := by
      unfold rateFormula
      rw [div_lt_iff₀ hden1, hθ, ha, hb]
      nlinarith [ht]
    have h2 : 0.058 < rateFormula θ c d := by
      unfold rateFormula
      rw [lt_div_iff₀ hden2, hθ, hc, hd]
      nlinarith [ht]
    exact ne_of_lt (lt_trans h1 h2)

end OMA.S_arxiv_1803_01082

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact OMA.S_arxiv_1803_01082.core (Real.sqrt 2) a b p c d q θ ht hlo hhi rfl rfl rfl rfl rfl rfl rfl
