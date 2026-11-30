import OMAStatements.S_mo_343532
import Mathlib

open Filter Topology MeasureTheory

open OMA.S_mo_343532 in
theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro α₁ α₂ a b _ _ h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold p
    split_ifs <;> positivity
  · intro x
    have hc := integral_comp_neg_Iic x (fun t => p a x (-t))
    simp only [neg_neg] at hc
    rw [hc]
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t => Real.exp (t + a - Real.exp (t + a) + Real.exp (a - x))) (fun t ht => by
        have ht' : -x < t := ht
        simp only [p]
        rw [if_pos (by linarith), show a - -t = t + a by ring])]
    have hd : ∀ t ∈ Set.Ici (-x), HasDerivAt
        (fun t : ℝ => -(Real.exp (-Real.exp (t + a)) * Real.exp (Real.exp (a - x))))
        (Real.exp (t + a - Real.exp (t + a) + Real.exp (a - x))) t := by
      intro t _
      have := ((((hasDerivAt_id' t).add_const a).exp.neg.exp).mul_const
        (Real.exp (Real.exp (a - x)))).neg
      refine this.congr_deriv ?_
      have e2 : ∀ u w c : ℝ, -((Real.exp u * -(Real.exp w * 1)) * Real.exp c) =
          Real.exp (u + w + c) := by
        intro u w c
        rw [Real.exp_add, Real.exp_add]
        ring
      rw [e2]
      congr 1
      simp only [Pi.neg_apply]
      ring
    have hlim : Tendsto (fun t : ℝ => -(Real.exp (-Real.exp (t + a)) * Real.exp (Real.exp (a - x))))
        atTop (𝓝 0) := by
      have t1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp
        (tendsto_atTop_add_const_right atTop a tendsto_id))).mul_const
          (Real.exp (Real.exp (a - x)))
      have t2 := t1.neg
      rw [show -(0 * Real.exp (Real.exp (a - x))) = (0 : ℝ) by ring] at t2
      exact t2
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ => by positivity) hlim]
    rw [show -x + a = a - x by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  · intro y
    set Q := α₂ * a - α₁ * b + b + a - y - Real.exp (a - y) with hQ
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x => f12 α₁ α₂ a b x * Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)))
      (fun x hx => by
        have hx' : y < x := hx
        simp only [p]
        rw [if_pos hx'.le])]
    have hd : ∀ x ∈ Set.Ici y, HasDerivAt
        (fun x : ℝ => -(Real.exp Q * Real.exp (-Real.exp (x + -b))))
        (f12 α₁ α₂ a b x * Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x))) x := by
      intro x _
      have := ((((hasDerivAt_id' x).add_const (-b)).exp.neg.exp).const_mul (Real.exp Q)).neg
      refine this.congr_deriv ?_
      have e1 : ∀ u v w : ℝ, -(Real.exp u * (Real.exp v * -(Real.exp w * 1))) =
          Real.exp (u + v + w) := by
        intro u v w
        rw [Real.exp_add, Real.exp_add]
        ring
      rw [e1]
      simp only [f12]
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.neg_apply]
      rw [hQ]
      have hxb : x + -b = x - b := by ring
      rw [hxb]
      linear_combination (-x) * h
    have hlim : Tendsto (fun x : ℝ => -(Real.exp Q * Real.exp (-Real.exp (x + -b))))
        atTop (𝓝 0) := by
      have t1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp
        (tendsto_atTop_add_const_right atTop (-b) tendsto_id))).const_mul (Real.exp Q)
      have t2 := t1.neg
      rw [show -(Real.exp Q * 0) = (0 : ℝ) by ring] at t2
      exact t2
    have hnn : ∀ x ∈ Set.Ioi y,
        0 ≤ f12 α₁ α₂ a b x * Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)) := by
      intro x _
      unfold f12
      positivity
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
    simp only [f21]
    rw [zero_sub, neg_neg, ← Real.exp_add]
    congr 1
    rw [hQ, show y + -b = y - b by ring]
    linear_combination (-(a - y + b)) * h
