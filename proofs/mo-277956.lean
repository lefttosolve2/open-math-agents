import OMAStatements.S_mo_277956
import Mathlib

namespace OMA.P277956w

open OMA.S_mo_277956 Set Real MeasureTheory

theorem integ (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t => Real.exp (-t) / t) (Ioi x) := by
  have hg : IntegrableOn (fun t => Real.exp (-t) / x) (Ioi x) := by
    have := (exp_neg_integrableOn_Ioi x one_pos).div_const x
    simp only [neg_mul, one_mul] at this
    exact this
  refine hg.mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) continuousOn_id
      (fun t ht => (hx.trans ht).ne')).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := hx.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (exp_pos _).le hx (le_of_lt ht)

theorem E1_eq (x : ℝ) (hx : 0 < x) :
    E1 x = E1 1 - ∫ t in (1 : ℝ)..x, Real.exp (-t) / t := by
  have := intervalIntegral.integral_Ioi_sub_Ioi' (integ x hx) (integ 1 one_pos)
  rw [intervalIntegral.integral_symm] at this
  unfold E1
  linarith

theorem E1_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt E1 (-(Real.exp (-x) / x)) x := by
  have hcont : ContinuousOn (fun t => Real.exp (-t) / t) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun t ht => ne_of_gt ht)
  have hII : IntervalIntegrable (fun t => Real.exp (-t) / t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rcases le_total 1 x with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_lt_of_le one_pos ht.1
    · rw [uIcc_of_ge h] at ht; exact lt_of_lt_of_le hx ht.1
  have hD := intervalIntegral.integral_hasDerivAt_right hII
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hcont.continuousAt (Ioi_mem_nhds hx))
  have hD2 := hD.const_sub (E1 1)
  apply hD2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact E1_eq y hy

theorem g_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => E1 y - Real.exp (-y)) (-(Real.exp (-x) / x) + Real.exp (-x)) x := by
  have h2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
    have := (hasDerivAt_neg x).exp
    simpa using this
  have := (E1_deriv x hx).sub h2
  rw [sub_neg_eq_add] at this
  exact this

theorem h_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => y * E1 y) (E1 x - Real.exp (-x)) x := by
  have := (hasDerivAt_id' x).mul (E1_deriv x hx)
  have key : E1 x - Real.exp (-x) = 1 * E1 x + x * -(Real.exp (-x) / x) := by
    rw [one_mul, mul_neg, mul_div_cancel₀ _ hx.ne', sub_eq_add_neg]
  rw [key]
  exact this

theorem g_cont (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun y => E1 y - Real.exp (-y)) (Icc a b) := fun y hy =>
  (g_deriv y (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

theorem h_cont (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun y => y * E1 y) (Icc a b) := fun y hy =>
  (h_deriv y (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

theorem g_anti (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    E1 b - Real.exp (-b) < E1 a - Real.exp (-a) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun y => E1 y - Real.exp (-y))
    (fun y => -(Real.exp (-y) / y) + Real.exp (-y)) hab (g_cont a b ha)
    (fun y hy => g_deriv y (ha.trans hy.1))
  have hc0 : 0 < c := ha.trans hc.1
  have hc1 : c < 1 := lt_of_lt_of_le hc.2 hb
  have hneg : -(Real.exp (-c) / c) + Real.exp (-c) < 0 := by
    have : Real.exp (-c) < Real.exp (-c) / c := by
      rw [lt_div_iff₀ hc0]
      have := exp_pos (-c)
      nlinarith
    linarith
  rw [hcd, div_lt_iff₀ (sub_pos.2 hab)] at hneg
  linarith

theorem g_neg (x : ℝ) (hx : 1 ≤ x) : E1 x - Real.exp (-x) < 0 := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : E1 (x + 1) - Real.exp (-(x + 1)) < 0 := by
    have hy : 1 < x + 1 := by linarith
    have hy0 : 0 < x + 1 := by linarith
    have hle : E1 (x + 1) ≤ ∫ t in Ioi (x + 1), Real.exp (-t) / (x + 1) := by
      have hg : IntegrableOn (fun t => Real.exp (-t) / (x + 1)) (Ioi (x + 1)) := by
        have := (exp_neg_integrableOn_Ioi (x + 1) one_pos).div_const (x + 1)
        simp only [neg_mul, one_mul] at this
        exact this
      apply setIntegral_mono_on (integ _ hy0) hg measurableSet_Ioi
      intro t ht
      exact div_le_div_of_nonneg_left (exp_pos _).le hy0 (le_of_lt ht)
    rw [integral_div, integral_exp_neg_Ioi] at hle
    have : Real.exp (-(x + 1)) / (x + 1) < Real.exp (-(x + 1)) := by
      rw [div_lt_iff₀ hy0]
      have := exp_pos (-(x + 1))
      nlinarith
    linarith
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun y => E1 y - Real.exp (-y))
    (fun y => -(Real.exp (-y) / y) + Real.exp (-y)) (by linarith : x < x + 1) (g_cont x (x + 1) hx0)
    (fun y hy => g_deriv y (hx0.trans hy.1))
  have hc0 : 0 < c := hx0.trans hc.1
  have hc1 : 1 < c := lt_of_le_of_lt hx hc.1
  have hpos : 0 < -(Real.exp (-c) / c) + Real.exp (-c) := by
    have : Real.exp (-c) / c < Real.exp (-c) := by
      rw [div_lt_iff₀ hc0]
      have := exp_pos (-c)
      nlinarith
    linarith
  rw [hcd, add_sub_cancel_left, div_one] at hpos
  linarith

theorem lt_one (x : ℝ) (hx : 0 < x) (h : E1 x = Real.exp (-x)) : x < 1 := by
  by_contra hc
  have := g_neg x (le_of_not_gt hc)
  rw [h, sub_self] at this
  exact lt_irrefl _ this

end OMA.P277956w

open OMA.S_mo_277956 OMA.P277956w in
theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨?_, ?_⟩
  · intro x₀ h0 he x hx
    have h01 := lt_one x₀ h0 he
    have hz : E1 x₀ - Real.exp (-x₀) = 0 := by rw [he, sub_self]
    rcases lt_trichotomy x x₀ with h | h | h
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun y => y * E1 y)
        (fun y => E1 y - Real.exp (-y)) h (h_cont x x₀ hx)
        (fun y hy => h_deriv y (hx.trans hy.1))
      have hgc : 0 < E1 c - Real.exp (-c) := by
        have := g_anti c x₀ (hx.trans hc.1) hc.2 h01.le
        linarith
      rw [hcd, lt_div_iff₀ (sub_pos.2 h), zero_mul] at hgc
      linarith
    · rw [h]
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun y => y * E1 y)
        (fun y => E1 y - Real.exp (-y)) h (h_cont x₀ x h0)
        (fun y hy => h_deriv y (h0.trans hy.1))
      have hgc : E1 c - Real.exp (-c) < 0 := by
        rcases le_or_gt c 1 with h1 | h1
        · have := g_anti x₀ c h0 hc.1 h1
          linarith
        · exact g_neg c h1.le
      rw [hcd, div_lt_iff₀ (sub_pos.2 h), zero_mul] at hgc
      linarith
  · intro x₀ x₁ h0 h1 he0 he1
    have a0 := lt_one x₀ h0 he0
    have a1 := lt_one x₁ h1 he1
    rcases lt_trichotomy x₀ x₁ with h | h | h
    · have := g_anti x₀ x₁ h0 h a1.le
      rw [he0, he1] at this
      simp at this
    · exact h
    · have := g_anti x₁ x₀ h1 h a0.le
      rw [he0, he1] at this
      simp at this
