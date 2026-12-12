import OMAStatements.S_mo_352852
import Mathlib

/-!
Parts 1 to 4 are direct computations (positivity of the sine on `(0, pi)`, chain rule for the
angular modes, derivative of real powers, comparison of `pi / theta` with `1/2`, `1`, `2`).
For part 5, along the ray `theta = 0` the difference of the model equals
`-(c0 lam / 4) r^2 + c1 r^nu` with `nu = pi / theta0`, so for `r > 0` the quotient by `r^alpha`
is `|-(c0 lam / 4) r^(2 - alpha) + c1 r^(nu - alpha)|`, and `r^p` tends to `0` at `0+` for `p > 0`.
-/

open OMA.S_mo_352852 in
theorem OMA.solution : type_of% @OMA.S_mo_352852.main := by
  have HN : ∀ θ : ℝ, neumannIndex θ 1 = Real.pi / θ := by
    intro θ
    unfold neumannIndex
    rw [Nat.cast_one, one_mul]
  have G : ∀ θ₀ lam c₀ c₁ : ℝ, neumannIndex θ₀ 1 ≠ 0 → ∀ r : ℝ,
      cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0 =
        -(c₀ * lam / 4) * r ^ 2 + c₁ * r ^ neumannIndex θ₀ 1 := by
    intro θ₀ lam c₀ c₁ hν r
    unfold cornerLeadingModel radialHelmholtzQuad angularMode
    rw [mul_zero, Real.cos_zero, Real.zero_rpow hν]
    ring
  have L : ∀ p : ℝ, 0 < p →
      Filter.Tendsto (fun r : ℝ => r ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro p hp
    have h : Filter.Tendsto (fun r : ℝ => r ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) :=
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have E : ∀ θ₀ lam c₀ c₁ α : ℝ, neumannIndex θ₀ 1 ≠ 0 →
      (fun r : ℝ => |(-(c₀ * lam / 4)) * r ^ (2 - α) + c₁ * r ^ (neumannIndex θ₀ 1 - α)|)
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun r : ℝ => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0| /
        r ^ α) := by
    intro θ₀ lam c₀ c₁ α hν
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hpos : 0 < r ^ α := Real.rpow_pos_of_pos hr' α
    rw [G θ₀ lam c₀ c₁ hν r, Real.rpow_sub hr', Real.rpow_sub hr', Real.rpow_two]
    conv_rhs => rw [← abs_of_pos hpos, ← abs_div]
    congr 1
    ring
  have hb : ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ ≤ Real.pi / 2 → optimalExponent θ₀ = 2 := by
    intro θ h0 h
    unfold optimalExponent
    apply min_eq_left
    rw [le_div_iff₀ h0]
    linarith
  refine ⟨?_, ?_, ?_, ⟨?_, hb, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro θ₀ v₁ v₂ h0 hπ hv2 h
    refine ⟨?_, hv2⟩
    have hs : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    rw [hv2, mul_zero, add_zero] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (neg_eq_zero.mp h') hs.ne'
    · exact h'
  · intro θ₀ k h0
    have hlin : ∀ θ : ℝ,
        HasDerivAt (fun t => neumannIndex θ₀ k * t) (neumannIndex θ₀ k) θ :=
      fun θ => hasDerivAt_const_mul _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ
      have h2 : HasDerivAt (angularMode θ₀ k)
          (-Real.sin (neumannIndex θ₀ k * θ) * neumannIndex θ₀ k) θ := (hlin θ).cos
      have e : -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ) =
          -Real.sin (neumannIndex θ₀ k * θ) * neumannIndex θ₀ k := by ring
      rw [e]
      exact h2
    · rw [mul_zero, Real.sin_zero, mul_zero]
    · have e : neumannIndex θ₀ k * θ₀ = k * Real.pi := by
        unfold neumannIndex
        rw [div_mul_eq_mul_div, mul_div_assoc, div_self h0.ne', mul_one]
      rw [e, Real.sin_nat_mul_pi, mul_zero]
    · intro θ
      have h2 := ((hlin θ).sin).const_mul (-neumannIndex θ₀ k)
      have e : -(neumannIndex θ₀ k) ^ 2 * angularMode θ₀ k θ =
          -neumannIndex θ₀ k * (Real.cos (neumannIndex θ₀ k * θ) * neumannIndex θ₀ k) := by
        show -(neumannIndex θ₀ k) ^ 2 * Real.cos (neumannIndex θ₀ k * θ) = _
        ring
      rw [e]
      exact h2
  · intro θ₀ lam r k _ hr
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'), ?_, ?_, ?_, hasDerivAt_const_mul _, ?_⟩
    · have h := (Real.hasDerivAt_rpow_const (p := neumannIndex θ₀ k - 1)
        (Or.inl hr.ne')).const_mul (neumannIndex θ₀ k)
      have e : neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2) =
          neumannIndex θ₀ k *
            ((neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 1 - 1)) := by
        rw [show neumannIndex θ₀ k - 1 - 1 = neumannIndex θ₀ k - 2 by ring]
        ring
      rw [e]
      exact h
    · have e1 : r ^ (neumannIndex θ₀ k - 1) = r ^ neumannIndex θ₀ k * r⁻¹ := by
        rw [Real.rpow_sub_one hr.ne', div_eq_mul_inv]
      have e2 : r ^ (neumannIndex θ₀ k - 2) = r ^ neumannIndex θ₀ k * r⁻¹ ^ 2 := by
        rw [Real.rpow_sub hr, Real.rpow_two, div_eq_mul_inv, inv_pow]
      rw [e1, e2]
      ring
    · have h : HasDerivAt (radialHelmholtzQuad lam)
          (-(lam / 4 * (((2 : ℕ) : ℝ) * r ^ (2 - 1)))) r :=
        ((hasDerivAt_pow 2 r).const_mul (lam / 4)).const_sub 1
      have e : -(lam / 2) * r = -(lam / 4 * (((2 : ℕ) : ℝ) * r ^ (2 - 1))) := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
        ring
      rw [e]
      exact h
    · have h : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
      linear_combination (-(lam / 2)) * h
  · exact hb _ (by positivity) (by linarith [Real.pi_pos])
  · intro θ₀ h1 h2
    have hθ : 0 < θ₀ := by linarith [Real.pi_pos]
    have hlt : Real.pi / θ₀ < 2 := by
      rw [div_lt_iff₀ hθ]
      linarith
    have hgt : 1 < Real.pi / θ₀ := by
      rw [lt_div_iff₀ hθ]
      linarith
    have e : optimalExponent θ₀ = Real.pi / θ₀ := by
      unfold optimalExponent
      exact min_eq_right hlt.le
    refine ⟨e, ?_, ?_⟩
    · rw [e]
      exact hgt
    · rw [e]
      exact hlt
  · intro θ₀ h1 h2
    have hθ : 0 < θ₀ := by linarith [Real.pi_pos]
    have hlt : Real.pi / θ₀ < 1 := by
      rw [div_lt_iff₀ hθ]
      linarith
    have hgt : 1 / 2 < Real.pi / θ₀ := by
      rw [lt_div_iff₀ hθ]
      linarith
    have e : optimalExponent θ₀ = Real.pi / θ₀ := by
      unfold optimalExponent
      exact min_eq_right (by linarith)
    refine ⟨e, ?_, ?_⟩
    · rw [e]
      exact hgt
    · rw [e]
      exact hlt
  · intro θ₀ lam c₀ c₁ α h0 hα
    have hν := HN θ₀
    have hpos : 0 < neumannIndex θ₀ 1 := by
      rw [hν]
      exact div_pos Real.pi_pos h0
    have hα' : α < 2 ∧ α < Real.pi / θ₀ := lt_min_iff.mp hα
    have hg := (((L (2 - α) (by linarith)).const_mul (-(c₀ * lam / 4))).add
      ((L (neumannIndex θ₀ 1 - α) (by rw [hν]; linarith)).const_mul c₁)).abs
    rw [mul_zero, mul_zero, add_zero, abs_zero] at hg
    exact hg.congr' (E θ₀ lam c₀ c₁ α hpos.ne')
  · intro lam c₀ c₁ hlam hc
    refine ⟨?_, div_pos (mul_pos (abs_pos.mpr hc) hlam) (by norm_num)⟩
    have h3 : neumannIndex (Real.pi / 3) 1 = 3 := by
      rw [HN, div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self Real.pi_ne_zero, mul_one]
    have h1 : Filter.Tendsto (fun r : ℝ => r ^ ((2 : ℝ) - 2)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 1) := by
      simp only [sub_self, Real.rpow_zero]
      exact tendsto_const_nhds
    have hg := ((h1.const_mul (-(c₀ * lam / 4))).add
      ((L (neumannIndex (Real.pi / 3) 1 - 2) (by rw [h3]; norm_num)).const_mul c₁)).abs
    rw [mul_one, mul_zero, add_zero, abs_neg, abs_div, abs_mul, abs_of_pos hlam,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hg
    exact hg.congr' (E (Real.pi / 3) lam c₀ c₁ 2 (by rw [h3]; norm_num))
  · intro θ₀ lam c₀ c₁ hθ hc
    refine ⟨?_, abs_pos.mpr hc⟩
    have h0 : 0 < θ₀ := by linarith [Real.pi_pos]
    have hν := HN θ₀
    have hpos : 0 < neumannIndex θ₀ 1 := by
      rw [hν]
      exact div_pos Real.pi_pos h0
    have h2 : Real.pi / θ₀ < 2 := by
      rw [div_lt_iff₀ h0]
      linarith
    have h1 : Filter.Tendsto (fun r : ℝ => r ^ (neumannIndex θ₀ 1 - Real.pi / θ₀))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simp only [hν, sub_self, Real.rpow_zero]
      exact tendsto_const_nhds
    have hg := (((L (2 - Real.pi / θ₀) (by linarith)).const_mul (-(c₀ * lam / 4))).add
      (h1.const_mul c₁)).abs
    rw [mul_zero, mul_one, zero_add] at hg
    exact hg.congr' (E θ₀ lam c₀ c₁ (Real.pi / θ₀) hpos.ne')
