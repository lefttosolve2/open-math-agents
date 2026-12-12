import OMAStatements.S_mo_352852
import Mathlib
-- Credit: @pankajarm

namespace OMA.X170w5A
open OMA.S_mo_352852 Filter Topology

lemma rpow_tend (p : ℝ) (hp : 0 < p) :
    Tendsto (fun r : ℝ => r ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : ContinuousAt (fun r : ℝ => r ^ p) 0 := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have h2 := h.tendsto
  rw [Real.zero_rpow hp.ne'] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma diff_eq (θ₀ lam c₀ c₁ r : ℝ) (hθ : 0 < θ₀) :
    cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0
      = -(c₀ * lam / 4) * r ^ 2 + c₁ * r ^ (Real.pi / θ₀) := by
  have hν : neumannIndex θ₀ 1 = Real.pi / θ₀ := by simp [neumannIndex]
  have hp : 0 < Real.pi / θ₀ := div_pos Real.pi_pos hθ
  simp only [cornerLeadingModel, radialHelmholtzQuad, angularMode, hν, mul_zero, Real.cos_zero,
    Real.zero_rpow hp.ne']
  ring

lemma quot_eq (a b r α p : ℝ) (hr : 0 < r) :
    |a * r ^ 2 + b * r ^ p| / r ^ α = |a * r ^ ((2:ℝ) - α) + b * r ^ (p - α)| := by
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have e : a * r ^ 2 + b * r ^ p = (a * r ^ ((2:ℝ) - α) + b * r ^ (p - α)) * r ^ α := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr]
    simp only [sub_add_cancel]
    norm_cast
  rw [e, abs_mul, abs_of_pos hrα, mul_div_cancel_right₀ _ hrα.ne']

theorem part5a (θ₀ lam c₀ c₁ α : ℝ) (hθ : 0 < θ₀) (hα : α < optimalExponent θ₀) :
    Tendsto
      (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0| /
        r ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : α < 2 := lt_of_lt_of_le hα (min_le_left _ _)
  have h2 : α < Real.pi / θ₀ := lt_of_lt_of_le hα (min_le_right _ _)
  have hl : Tendsto (fun r : ℝ => |-(c₀ * lam / 4) * r ^ ((2:ℝ) - α) + c₁ * r ^ (Real.pi / θ₀ - α)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (((rpow_tend _ (sub_pos.2 h1)).const_mul (-(c₀ * lam / 4))).add
      ((rpow_tend _ (sub_pos.2 h2)).const_mul c₁)).abs
    simpa using this
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [diff_eq _ _ _ _ _ hθ, quot_eq _ _ _ _ _ hr]

theorem part5b (lam c₀ c₁ : ℝ) (hl : 0 < lam) (hc : c₀ ≠ 0) :
    Tendsto (fun r => |cornerLeadingModel (Real.pi / 3) lam c₀ c₁ r 0 -
        cornerLeadingModel (Real.pi / 3) lam c₀ c₁ 0 0| / r ^ (2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (|c₀| * lam / 4)) ∧ 0 < |c₀| * lam / 4 := by
  have hθ : (0:ℝ) < Real.pi / 3 := by positivity
  have h3 : Real.pi / (Real.pi / 3) = 3 := by field_simp
  refine ⟨?_, by positivity⟩
  have hl2 : Tendsto (fun r : ℝ => |-(c₀ * lam / 4) * r ^ ((2:ℝ) - 2) + c₁ * r ^ ((3:ℝ) - 2)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (|c₀| * lam / 4)) := by
    have := ((tendsto_const_nhds (x := -(c₀ * lam / 4))).add
      ((rpow_tend ((3:ℝ) - 2) (by norm_num)).const_mul c₁)).abs
    convert this.congr' ?_ using 2
    · rw [show -(c₀ * lam / 4) + c₁ * 0 = -(c₀ * lam / 4) by ring, abs_neg, abs_div, abs_mul,
        abs_of_pos hl]; norm_num
    · filter_upwards with r
      simp
  refine hl2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [diff_eq _ _ _ _ _ hθ, quot_eq _ _ _ _ _ hr, h3]

theorem part5c (θ₀ lam c₀ c₁ : ℝ) (hθ : Real.pi / 2 < θ₀) (hc : c₁ ≠ 0) :
    Tendsto (fun r => |cornerLeadingModel θ₀ lam c₀ c₁ r 0 -
        cornerLeadingModel θ₀ lam c₀ c₁ 0 0| / r ^ (Real.pi / θ₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) ∧ 0 < |c₁| := by
  have hθ0 : 0 < θ₀ := lt_trans (by positivity) hθ
  have hν : Real.pi / θ₀ < 2 := by
    rw [div_lt_iff₀ hθ0]; linarith
  refine ⟨?_, abs_pos.2 hc⟩
  have hl2 : Tendsto (fun r : ℝ => |-(c₀ * lam / 4) * r ^ ((2:ℝ) - Real.pi / θ₀) +
      c₁ * r ^ (Real.pi / θ₀ - Real.pi / θ₀)|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) := by
    have := (((rpow_tend _ (sub_pos.2 hν)).const_mul (-(c₀ * lam / 4))).add
      (tendsto_const_nhds (x := c₁))).abs
    convert this.congr' ?_ using 2
    · simp
    · filter_upwards with r
      simp
  refine hl2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [diff_eq _ _ _ _ _ hθ0, quot_eq _ _ _ _ _ hr]

theorem part3 (θ₀ lam r : ℝ) (k : ℕ) (hθ : 0 < θ₀) (hr : 0 < r) :
      HasDerivAt (fun s => s ^ neumannIndex θ₀ k)
        (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) r ∧
      HasDerivAt (fun s => neumannIndex θ₀ k * s ^ (neumannIndex θ₀ k - 1))
        (neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2)) r ∧
      neumannIndex θ₀ k * (neumannIndex θ₀ k - 1) * r ^ (neumannIndex θ₀ k - 2) +
        r⁻¹ * (neumannIndex θ₀ k * r ^ (neumannIndex θ₀ k - 1)) -
        r⁻¹ ^ 2 * ((neumannIndex θ₀ k) ^ 2 * r ^ neumannIndex θ₀ k) = 0 ∧
      HasDerivAt (radialHelmholtzQuad lam) (-(lam / 2) * r) r ∧
      HasDerivAt (fun s => -(lam / 2) * s) (-(lam / 2)) r ∧
      -(lam / 2) + r⁻¹ * (-(lam / 2) * r) = -lam := by
  set ν := neumannIndex θ₀ k
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'), ?_, ?_, ?_, ?_, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hr.ne')).const_mul ν
    refine this.congr_deriv ?_
    have : ν - 1 - 1 = ν - 2 := by ring
    rw [this]; ring
  · have e1 : r ^ (ν - 1) = r ^ ν * r⁻¹ := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
    have e2 : r ^ (ν - 2) = r ^ ν * r⁻¹ ^ 2 := by
      rw [Real.rpow_sub hr, div_eq_mul_inv]; norm_cast; rw [inv_pow]
    rw [e1, e2]; ring
  · have := ((hasDerivAt_pow 2 r).const_mul (lam / 4)).const_sub 1
    have hf : radialHelmholtzQuad lam = fun x => 1 - lam / 4 * x ^ 2 := by
      funext s; simp [radialHelmholtzQuad]
    rw [hf]
    refine this.congr_deriv ?_
    push_cast; ring
  · simpa using (hasDerivAt_id r).const_mul (-(lam / 2))
  · field_simp; ring

theorem part2 (θ₀ : ℝ) (k : ℕ) (hθ : 0 < θ₀) :
      (∀ θ, HasDerivAt (angularMode θ₀ k)
        (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ)) θ) ∧
      (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * 0) = 0) ∧
      (-neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * θ₀) = 0) ∧
      (∀ θ, HasDerivAt (fun t => -neumannIndex θ₀ k * Real.sin (neumannIndex θ₀ k * t))
        (-(neumannIndex θ₀ k) ^ 2 * angularMode θ₀ k θ) θ) := by
  set ν := neumannIndex θ₀ k with hν
  refine ⟨fun θ => ?_, by simp, ?_, fun θ => ?_⟩
  · have := ((hasDerivAt_id θ).const_mul ν).cos
    have hf : angularMode θ₀ k = fun x => Real.cos (ν * id x) := by
      funext s; simp [angularMode, ν]
    rw [hf]
    refine this.congr_deriv ?_
    simp; ring
  · have : ν * θ₀ = (k : ℤ) * Real.pi := by
      rw [hν, neumannIndex]; field_simp; push_cast; ring
    rw [this, Real.sin_int_mul_pi]; simp
  · have := (((hasDerivAt_id θ).const_mul ν).sin).const_mul (-ν)
    refine this.congr_deriv ?_
    simp [angularMode, ← hν]; ring

theorem final : type_of% @OMA.S_mo_352852.main := by
  refine ⟨?_, fun θ₀ k hθ => part2 θ₀ k hθ, fun θ₀ lam r k hθ hr => part3 θ₀ lam r k hθ hr,
    ⟨?_, ?_, ?_, ?_⟩, part5a, part5b, part5c⟩
  · intro θ₀ v₁ v₂ h0 hπ hv2 h
    subst hv2
    have hs : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    refine ⟨?_, rfl⟩
    have : Real.sin θ₀ * v₁ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  · have : Real.pi / (Real.pi / 3) = 3 := by field_simp
    simp only [optimalExponent, this]; norm_num
  · intro θ₀ h0 h1
    have : 2 ≤ Real.pi / θ₀ := by rw [le_div_iff₀ h0]; linarith
    simp [optimalExponent, this]
  · intro θ₀ h0 h1
    have hθ0 : 0 < θ₀ := lt_trans (by positivity) h0
    have a1 : Real.pi / θ₀ < 2 := by rw [div_lt_iff₀ hθ0]; linarith
    have a2 : 1 < Real.pi / θ₀ := by rw [lt_div_iff₀ hθ0]; linarith
    simp only [optimalExponent, min_eq_right a1.le]
    exact ⟨trivial, a2, a1⟩
  · intro θ₀ h0 h1
    have hθ0 : 0 < θ₀ := lt_trans Real.pi_pos h0
    have a1 : Real.pi / θ₀ < 1 := by rw [div_lt_iff₀ hθ0]; linarith
    have a2 : 1 / 2 < Real.pi / θ₀ := by rw [lt_div_iff₀ hθ0]; linarith
    simp only [optimalExponent, min_eq_right (by linarith : Real.pi / θ₀ ≤ 2)]
    exact ⟨trivial, a2, a1⟩

end OMA.X170w5A

theorem OMA.solution : type_of% @OMA.S_mo_352852.main := OMA.X170w5A.final
