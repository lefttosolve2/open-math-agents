import OMAStatements.S_mo_255229
import Mathlib

-- Problem: mo-255229
-- Upstream: https://mathoverflow.net/questions/255229
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_255229

open OMA.S_mo_255229

lemma int_one_sub (c : ℝ) : ∫ u in (0:ℝ)..c, (1 - u) = c - c ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _)]
  simp [integral_id]

lemma int_quad : ∫ u in (0:ℝ)..1, u * (1 - u) = 1 / 6 := by
  have : (fun u : ℝ => u * (1 - u)) = fun u => u - u ^ 2 := by ext u; ring
  rw [this, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _)]
  simp [integral_id, integral_pow]
  norm_num

lemma beta_low (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 6 ≤ ∫ u in (0:ℝ)..1, u ^ s * (1 - u) ^ (1 - s) := by
  rw [← int_quad]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  · exact ((Real.continuous_rpow_const hs0).mul ((Real.continuous_rpow_const
      (by linarith)).comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  · intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have h1 : u ≤ u ^ s := by
      have := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 hs0 hs1
      rwa [Real.rpow_one] at this
    have h2 : 1 - u ≤ (1 - u) ^ (1 - s) := by
      have := Real.rpow_le_rpow_of_exponent_ge' (by linarith : (0:ℝ) ≤ 1 - u)
        (by linarith : 1 - u ≤ 1) (by linarith : (0:ℝ) ≤ 1 - s) (by linarith : 1 - s ≤ 1)
      rwa [Real.rpow_one] at this
    exact mul_le_mul h1 h2 (by linarith) (le_trans hu0 h1)

lemma integ (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    IntervalIntegrable (fun u : ℝ => u ^ (t - 1) * (1 - u) ^ (1 - t)) MeasureTheory.volume 0 c :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
    ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_const.sub continuous_id)).continuousOn

lemma inc_low (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c - c ^ 2 / 2 ≤ ∫ u in (0:ℝ)..c, u ^ (t - 1) * (1 - u) ^ (1 - t) := by
  rw [← int_one_sub]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hc0
    ((continuous_const.sub continuous_id').intervalIntegrable _ _) (integ t c ht0 ht1)
  intro u hu
  obtain ⟨hu0, hu1⟩ := hu
  have h1 : 1 ≤ u ^ (t - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 (by linarith) (by linarith)
  have h2 : 1 - u ≤ (1 - u) ^ (1 - t) := by
    have := Real.rpow_le_rpow_of_exponent_ge' (by linarith : (0:ℝ) ≤ 1 - u)
      (by linarith : 1 - u ≤ 1) (by linarith : (0:ℝ) ≤ 1 - t) (by linarith : 1 - t ≤ 1)
    rwa [Real.rpow_one] at this
  show 1 - u ≤ _
  nlinarith

lemma beta_up (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in (0:ℝ)..1, u ^ (t - 1) * (1 - u) ^ (1 - t) ≤ 1 / t := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integ t 1 ht0 ht1)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < t - 1))
    (fun u hu => mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)))
  rw [integral_rpow (Or.inl (by linarith))] at h
  have e : t - 1 + 1 = t := by ring
  rw [e, Real.one_rpow, Real.zero_rpow ht0.ne'] at h
  simpa using h

lemma key (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    lhs t (1 / 2) 1 ≤ 3 * (1 - t) ∧ 3 / 8 ≤ incBeta (1 / 2) (t * 1) (1 + 1 * (1 - t)) ∧
      1 / 2 ≤ betaFn (t * 1) (1 + 1 * (1 - t)) ∧ betaFn (t * 1) (1 + 1 * (1 - t)) ≤ 1 / t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lhs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3) (a := t) (b := 1)
      (f := fun s => (1 / 2 : ℝ) ^ (s * 1) * (1 - 1 / 2) ^ (1 * (1 - s)) /
        betaFn (1 + s * 1) (1 + 1 * (1 - s))) ?_
    · rw [abs_of_pos (by linarith)] at this
      exact le_trans (le_abs_self _) this
    · intro s hs
      rw [Set.uIoc_of_le ht1.le] at hs
      obtain ⟨hs0, hs1⟩ := hs
      have hb : betaFn (1 + s * 1) (1 + 1 * (1 - s)) =
          ∫ u in (0:ℝ)..1, u ^ s * (1 - u) ^ (1 - s) := by
        unfold betaFn
        simp only [mul_one, one_mul, add_sub_cancel_left]
      have hn : (1 / 2 : ℝ) ^ (s * 1) * (1 - 1 / 2) ^ (1 * (1 - s)) = 1 / 2 := by
        rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_one, one_mul,
          ← Real.rpow_add (by norm_num : (0:ℝ) < 1 / 2), add_sub_cancel, Real.rpow_one]
      have hB := beta_low s (by linarith) hs1
      rw [hb, hn, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
      linarith
  · unfold incBeta
    have := inc_low t (1 / 2) ht0 ht1 (by norm_num) (by norm_num)
    simp only [mul_one, one_mul, add_sub_cancel_left]
    norm_num at this ⊢
    linarith
  · unfold betaFn
    have := inc_low t 1 ht0 ht1 (by norm_num) (by norm_num)
    simp only [mul_one, one_mul, add_sub_cancel_left]
    norm_num at this ⊢
    linarith
  · unfold betaFn
    simp only [mul_one, one_mul, add_sub_cancel_left]
    exact beta_up t ht0 ht1

end OMA.Aux_mo_255229

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  have ht0 : (0:ℝ) < 99 / 100 := by norm_num
  have ht1 : (99:ℝ) / 100 < 1 := by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := OMA.Aux_mo_255229.key (99 / 100) ht0 ht1
  rintro (h | h)
  · have := h (99 / 100) (1 / 2) 1 ht0 ht1 (by norm_num) (by norm_num) one_pos
    linarith
  · have := h (99 / 100) (1 / 2) 1 ht0 ht1 (by norm_num) (by norm_num) one_pos
    set I := OMA.S_mo_255229.incBeta (1 / 2) (99 / 100 * 1) (1 + 1 * (1 - 99 / 100))
    set B := OMA.S_mo_255229.betaFn (99 / 100 * 1) (1 + 1 * (1 - 99 / 100))
    have hB : 0 < B := by linarith
    have hBt : B * (99 / 100) ≤ 1 := by
      have := h4
      norm_num at this
      linarith
    have : I * (99 / 100) ≤ I / B := by
      rw [le_div_iff₀ hB]
      nlinarith
    linarith
