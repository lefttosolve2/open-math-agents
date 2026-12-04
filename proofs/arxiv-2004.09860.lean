import OMAStatements.S_arxiv_2004_09860

open scoped NNReal
open MeasureTheory
open OMA.S_arxiv_2004_09860
namespace D7Capillary

lemma derivative_integrable {S : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L S) (a b : ℝ) :
    IntervalIntegrable (deriv S) volume a b :=
  hL.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv

lemma weighted_integrable {S : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L S) (a b : ℝ) :
    IntervalIntegrable (fun z => z * deriv S z) volume a b :=
  (derivative_integrable hL a b).continuousOn_mul continuous_id.continuousOn

lemma derivative_integral {S : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L S) (a b : ℝ) :
    (∫ z in a..b, deriv S z) = S b - S a :=
  hL.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

lemma energy_bound {S : ℝ → ℝ} {L : ℝ≥0} (hm : Monotone S) (hL : LipschitzWith L S)
    (a b : ℝ) : capillaryEnergy S b - capillaryEnergy S a ≤ b * (S b - S a) := by
  unfold capillaryEnergy
  rw [intervalIntegral.integral_interval_sub_left (weighted_integrable hL 0 b)
    (weighted_integrable hL 0 a)]
  by_cases hab : a ≤ b
  · have h := intervalIntegral.integral_mono_on hab (weighted_integrable hL a b)
      ((derivative_integrable hL a b).const_mul b)
      (fun z hz => mul_le_mul_of_nonneg_right hz.2 hm.deriv_nonneg)
    simpa only [intervalIntegral.integral_const_mul, derivative_integral hL a b] using h
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    have h := intervalIntegral.integral_mono_on hba
      ((derivative_integrable hL b a).const_mul b) (weighted_integrable hL b a)
      (fun z hz => mul_le_mul_of_nonneg_right hz.1 hm.deriv_nonneg)
    rw [intervalIntegral.integral_const_mul, derivative_integral hL b a] at h
    rw [intervalIntegral.integral_symm]
    linarith

theorem whole : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hm hL _ a nw wet dt hdt
  dsimp only
  constructor
  · ring
  · have h := div_le_div_of_nonneg_right (energy_bound hm hL a (nw - wet)) hdt.le
    simpa only [mul_div_assoc] using h

end D7Capillary

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := D7Capillary.whole
