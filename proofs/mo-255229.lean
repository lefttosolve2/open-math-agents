import OMAStatements.S_mo_255229
import Mathlib

namespace OMA.MO255229
open OMA.S_mo_255229 intervalIntegral

/-- integrand of the beta function with exponents s, 1-s is continuous for s ∈ [0,1] -/
lemma cont_pow_pair {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Continuous (fun u : ℝ => u ^ s * (1 - u) ^ (1 - s)) := by
  have hA : Continuous (fun u : ℝ => u ^ s) := Real.continuous_rpow_const h0
  have hB : Continuous (fun u : ℝ => (1 - u) ^ (1 - s)) :=
    (Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id)
  exact hA.mul hB

/-- B(1+s, 2-s) ≥ 1/6 for s ∈ [0,1]. -/
lemma beta_lower {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1:ℝ) / 6 ≤ betaFn (1 + s * 1) (1 + 1 * (1 - s)) := by
  unfold betaFn
  have e1 : (1 + s * 1) - 1 = s := by ring
  have e2 : (1 + 1 * (1 - s)) - 1 = 1 - s := by ring
  rw [e1, e2]
  have hint : (∫ u in (0:ℝ)..1, u * (1 - u)) = 1 / 6 := by
    have : (fun u : ℝ => u * (1 - u)) = fun u => u - u ^ 2 := by
      funext u; ring
    rw [this, integral_sub intervalIntegral.intervalIntegrable_id
      (by exact (continuous_pow 2).intervalIntegrable _ _)]
    simp [integral_pow]
    norm_num
  rw [← hint]
  apply integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable _ _
  · exact (cont_pow_pair h0 h1).intervalIntegrable _ _
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have ha : u ≤ u ^ s := by
      have := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 h0 h1
      simpa using this
    have hb : 1 - u ≤ (1 - u) ^ (1 - s) := by
      have := Real.rpow_le_rpow_of_exponent_ge' (by linarith : (0:ℝ) ≤ 1 - u)
        (by linarith) (by linarith : (0:ℝ) ≤ 1 - s) (by linarith : 1 - s ≤ 1)
      simpa using this
    exact mul_le_mul ha hb (by linarith) (Real.rpow_nonneg hu0 _)

/-- the left side at t = 99/100, p = 1/2, φ = 1 is at most 6/100 -/
lemma lhs_small : lhs (99/100) (1/2) 1 ≤ 6 / 100 := by
  unfold lhs
  have key : ∀ s ∈ Set.uIoc (99/100 : ℝ) 1,
      ‖(1/2 : ℝ) ^ (s * 1) * (1 - 1/2) ^ (1 * (1 - s)) /
        betaFn (1 + s * 1) (1 + 1 * (1 - s))‖ ≤ 6 := by
    intro s hs
    rw [Set.uIoc_of_le (by norm_num)] at hs
    obtain ⟨hs0, hs1⟩ := hs
    have hB := beta_lower (s := s) (by linarith) hs1
    have hBpos : 0 < betaFn (1 + s * 1) (1 + 1 * (1 - s)) := by linarith
    have hn0 : 0 ≤ (1/2 : ℝ) ^ (s * 1) * (1 - 1/2) ^ (1 * (1 - s)) := by positivity
    have hn1 : (1/2 : ℝ) ^ (s * 1) * (1 - 1/2) ^ (1 * (1 - s)) ≤ 1 := by
      have a1 : (1/2 : ℝ) ^ (s * 1) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
      have a2 : (1 - 1/2 : ℝ) ^ (1 * (1 - s)) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
      have a3 : 0 ≤ (1 - 1/2 : ℝ) ^ (1 * (1 - s)) := by positivity
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn0 hBpos.le)]
    rw [div_le_iff₀ hBpos]
    nlinarith
  have := norm_integral_le_of_norm_le_const key
  have h2 : |(1:ℝ) - 99/100| = 1/100 := by norm_num
  rw [h2] at this
  have h3 := le_abs_self (∫ s in (99/100:ℝ)..1, (1/2 : ℝ) ^ (s * 1) * (1 - 1/2) ^ (1 * (1 - s)) /
        betaFn (1 + s * 1) (1 + 1 * (1 - s)))
  rw [← Real.norm_eq_abs] at h3
  linarith

/-- integrability of u^(t-1) (1-u)^(1-t) on [0, x] for t ∈ (0,1] -/
lemma integrable_inc {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun u : ℝ => u ^ (t - 1) * (1 - u) ^ (1 - t)) MeasureTheory.volume 0 x := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · exact ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_const.sub continuous_id)).continuousOn

lemma inc_lower : (1:ℝ) / 4 ≤ incBeta (1/2) (99/100 * 1) (1 + 1 * (1 - 99/100)) := by
  unfold incBeta
  have e1 : (99/100 * 1 : ℝ) - 1 = 99/100 - 1 := by ring
  have e2 : (1 + 1 * (1 - 99/100) : ℝ) - 1 = 1 - 99/100 := by ring
  rw [e1, e2]
  have hc : (∫ u in (0:ℝ)..(1/2), (1:ℝ)/2) = 1/4 := by simp; norm_num
  rw [← hc]
  apply integral_mono_on_of_le_Ioo (by norm_num)
  · exact intervalIntegrable_const
  · exact integrable_inc (by norm_num) (by norm_num)
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have ha : 1 ≤ u ^ ((99:ℝ)/100 - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 (by linarith) (by norm_num)
    have hb : 1 - u ≤ (1 - u) ^ (1 - (99:ℝ)/100) := by
      have := Real.rpow_le_rpow_of_exponent_ge' (by linarith : (0:ℝ) ≤ 1 - u)
        (by linarith) (by norm_num : (0:ℝ) ≤ 1 - 99/100) (by norm_num : 1 - (99:ℝ)/100 ≤ 1)
      simpa using this
    have hb' : (1:ℝ)/2 ≤ (1 - u) ^ (1 - (99:ℝ)/100) := by linarith
    nlinarith

lemma beta_upper : betaFn (99/100 * 1) (1 + 1 * (1 - 99/100)) ≤ 100 / 99 := by
  unfold betaFn
  have e1 : (99/100 * 1 : ℝ) - 1 = 99/100 - 1 := by ring
  have e2 : (1 + 1 * (1 - 99/100) : ℝ) - 1 = 1 - 99/100 := by ring
  rw [e1, e2]
  have hc : (∫ u in (0:ℝ)..1, u ^ ((99:ℝ)/100 - 1)) = 100/99 := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [← hc]
  apply integral_mono_on (by norm_num)
  · exact integrable_inc (by norm_num) (by norm_num)
  · exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have h1 : (1 - u) ^ (1 - (99:ℝ)/100) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    have h2 : 0 ≤ u ^ ((99:ℝ)/100 - 1) := Real.rpow_nonneg hu0 _
    nlinarith

lemma beta_pos : 0 < betaFn (99/100 * 1) (1 + 1 * (1 - 99/100)) := by
  unfold betaFn
  have e1 : (99/100 * 1 : ℝ) - 1 = 99/100 - 1 := by ring
  have e2 : (1 + 1 * (1 - 99/100) : ℝ) - 1 = 1 - 99/100 := by ring
  rw [e1, e2]
  have hc : (∫ u in (0:ℝ)..1, (1 - u)) = 1/2 := by
    rw [integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp; norm_num
  have : (∫ u in (0:ℝ)..1, (1 - u)) ≤
      ∫ u in (0:ℝ)..1, u ^ ((99:ℝ)/100 - 1) * (1 - u) ^ (1 - (99:ℝ)/100) := by
    apply integral_mono_on_of_le_Ioo (by norm_num)
    · exact (by fun_prop : Continuous (fun u : ℝ => 1 - u)).intervalIntegrable _ _
    · exact integrable_inc (by norm_num) (by norm_num)
    · intro u hu
      obtain ⟨hu0, hu1⟩ := hu
      have ha : 1 ≤ u ^ ((99:ℝ)/100 - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 (by linarith) (by norm_num)
      have hb : 1 - u ≤ (1 - u) ^ (1 - (99:ℝ)/100) := by
        have := Real.rpow_le_rpow_of_exponent_ge' (by linarith : (0:ℝ) ≤ 1 - u)
          (by linarith) (by norm_num : (0:ℝ) ≤ 1 - 99/100) (by norm_num : 1 - (99:ℝ)/100 ≤ 1)
        simpa using this
      nlinarith
  linarith

end OMA.MO255229

open OMA.MO255229 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  rintro (h | h)
  · have e := h (99/100) (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := lhs_small
    have h2 := inc_lower
    linarith
  · have e := h (99/100) (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := lhs_small
    have h2 := inc_lower
    have h3 := beta_upper
    have h4 := beta_pos
    have h5 : (1:ℝ)/4 / (100/99) ≤
        OMA.S_mo_255229.incBeta (1/2) (99/100 * 1) (1 + 1 * (1 - 99/100)) /
          OMA.S_mo_255229.betaFn (99/100 * 1) (1 + 1 * (1 - 99/100)) := by
      apply div_le_div₀ (by linarith) h2 h4 h3
    linarith
