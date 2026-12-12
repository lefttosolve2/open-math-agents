import OMAStatements.S_mo_352852
import Mathlib

namespace OMA.Sol352852
open OMA.S_mo_352852

theorem rpow_cont0 {p : ℝ} (hp : 0 < p) (a : ℝ) :
    Filter.Tendsto (fun r : ℝ => a * r ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).const_mul a).tendsto
  simp only [Real.zero_rpow hp.ne', mul_zero] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

theorem diff_eq (θ₀ lam c₀ c₁ : ℝ) (hθ : 0 < θ₀) (r : ℝ) :
    cornerLeadingModel θ₀ lam c₀ c₁ r 0 - cornerLeadingModel θ₀ lam c₀ c₁ 0 0 =
      -(c₀ * lam / 4) * r ^ 2 + c₁ * r ^ (Real.pi / θ₀) := by
  have hν : neumannIndex θ₀ 1 = Real.pi / θ₀ := by unfold neumannIndex; ring
  have hpos : Real.pi / θ₀ ≠ 0 := (div_pos Real.pi_pos hθ).ne'
  simp only [cornerLeadingModel, radialHelmholtzQuad, angularMode, hν, mul_zero, Real.cos_zero,
    Real.zero_rpow hpos]
  ring

end OMA.Sol352852

/-- Elementary trigonometric/rpow derivative identities; `optimalExponent` by comparing `π/θ₀`
with `2`; the corner model differs from its value at the corner by `-(c₀λ/4)r² + c₁ r^{π/θ₀}`,
so the limits follow from continuity of `r ↦ r^p` at `0` for `p > 0` (squeeze for the `o(r^α)`
claim, eventual equality on `r > 0` for the exact rates). -/
theorem OMA.solution : type_of% @OMA.S_mo_352852.main := by
  open OMA.S_mo_352852 OMA.Sol352852 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ₀ v₁ v₂ h0 hπ hv2 h
    have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    subst hv2
    refine ⟨?_, rfl⟩
    have : Real.sin θ₀ * v₁ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact h1
  · intro θ₀ k hθ
    refine ⟨fun θ => ?_, by simp, ?_, fun θ => ?_⟩
    · refine (((hasDerivAt_id θ).const_mul (neumannIndex θ₀ k)).cos).congr_deriv ?_
      simp only [id]; ring
    · have : neumannIndex θ₀ k * θ₀ = (k : ℝ) * Real.pi := by
        unfold neumannIndex; field_simp
      rw [this, Real.sin_nat_mul_pi]; ring
    · refine ((((hasDerivAt_id θ).const_mul (neumannIndex θ₀ k)).sin).const_mul
        (-neumannIndex θ₀ k)).congr_deriv ?_
      simp only [angularMode, id]; ring
  · intro θ₀ lam r k hθ hr
    have hr0 : r ≠ 0 := hr.ne'
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr0), ?_, ?_, ?_, ?_, ?_⟩
    · refine ((Real.hasDerivAt_rpow_const (p := neumannIndex θ₀ k - 1) (Or.inl hr0)).const_mul
        (neumannIndex θ₀ k)).congr_deriv ?_
      rw [show neumannIndex θ₀ k - 1 - 1 = neumannIndex θ₀ k - 2 by ring]; ring
    · rw [Real.rpow_sub hr, Real.rpow_sub_one hr0, Real.rpow_two]
      field_simp; ring
    · refine (((hasDerivAt_pow 2 r).const_mul (lam / 4)).const_sub 1).congr_deriv ?_
      simp; ring
    · refine ((hasDerivAt_id r).const_mul (-(lam / 2))).congr_deriv ?_
      simp
    · field_simp; ring
  · refine ⟨?_, fun θ₀ h0 h1 => ?_, fun θ₀ h0 h1 => ?_, fun θ₀ h0 h1 => ?_⟩
    · rw [optimalExponent, show Real.pi / (Real.pi / 3) = 3 by field_simp]; norm_num
    · rw [optimalExponent]; apply min_eq_left
      rw [le_div_iff₀ h0]; linarith
    · have hθ : 0 < θ₀ := by linarith [Real.pi_pos]
      have a1 : Real.pi / θ₀ < 2 := by rw [div_lt_iff₀ hθ]; linarith
      have a2 : 1 < Real.pi / θ₀ := by rw [lt_div_iff₀ hθ]; linarith
      rw [optimalExponent, min_eq_right a1.le]
      exact ⟨rfl, a2, a1⟩
    · have hθ : 0 < θ₀ := by linarith [Real.pi_pos]
      have a1 : Real.pi / θ₀ < 1 := by rw [div_lt_iff₀ hθ]; linarith
      have a2 : 1 / 2 < Real.pi / θ₀ := by rw [lt_div_iff₀ hθ]; linarith
      rw [optimalExponent, min_eq_right (by linarith)]
      exact ⟨rfl, a2, a1⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro θ₀ lam c₀ c₁ α hθ hα
      rw [optimalExponent, lt_min_iff] at hα
      obtain ⟨hα2, hαν⟩ := hα
      apply squeeze_zero' (g := fun r => |c₀ * lam / 4| * r ^ (2 - α) + |c₁| * r ^ (Real.pi / θ₀ - α))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : (0 : ℝ) < r := hr
        exact div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hr' _).le
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : (0 : ℝ) < r := hr
        rw [diff_eq θ₀ lam c₀ c₁ hθ, div_le_iff₀ (Real.rpow_pos_of_pos hr' α)]
        have e1 : r ^ (2 - α) * r ^ α = r ^ 2 := by
          rw [← Real.rpow_add hr', sub_add_cancel, Real.rpow_two]
        have e2 : r ^ (Real.pi / θ₀ - α) * r ^ α = r ^ (Real.pi / θ₀) := by
          rw [← Real.rpow_add hr', sub_add_cancel]
        calc |-(c₀ * lam / 4) * r ^ 2 + c₁ * r ^ (Real.pi / θ₀)|
            ≤ |-(c₀ * lam / 4) * r ^ 2| + |c₁ * r ^ (Real.pi / θ₀)| := abs_add_le _ _
          _ = |c₀ * lam / 4| * r ^ 2 + |c₁| * r ^ (Real.pi / θ₀) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < r ^ 2),
              abs_of_pos (Real.rpow_pos_of_pos hr' _)]
          _ = _ := by rw [← e1, ← e2]; ring
      · have := (rpow_cont0 (sub_pos.mpr hα2) |c₀ * lam / 4|).add
          (rpow_cont0 (sub_pos.mpr hαν) |c₁|)
        simpa using this
    · intro lam c₀ c₁ hl hc
      have hθ : (0 : ℝ) < Real.pi / 3 := by positivity
      have h3 : Real.pi / (Real.pi / 3) = 3 := by field_simp
      refine ⟨?_, by positivity⟩
      have hg : Filter.Tendsto (fun r : ℝ => |-(c₀ * lam / 4) + c₁ * r|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (|c₀| * lam / 4)) := by
        have hc : Continuous fun r : ℝ => |-(c₀ * lam / 4) + c₁ * r| := by fun_prop
        have := (hc.tendsto 0)
        simp only [mul_zero, add_zero, abs_neg] at this
        rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      refine hg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < r := hr
      rw [diff_eq _ lam c₀ c₁ hθ, h3, show ∀ X : ℝ, |X| / r ^ (2:ℝ) = |X / r ^ (2:ℝ)| from
        fun X => by rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr' 2)]]
      congr 1
      rw [Real.rpow_two, show r ^ (3 : ℝ) = r ^ 3 by exact_mod_cast Real.rpow_natCast r 3]
      field_simp
      try ring
    · intro θ₀ lam c₀ c₁ hθ hc
      have hθ0 : 0 < θ₀ := by linarith [Real.pi_pos]
      have hν : 0 < Real.pi / θ₀ := div_pos Real.pi_pos hθ0
      have hν2 : Real.pi / θ₀ < 2 := by rw [div_lt_iff₀ hθ0]; linarith
      refine ⟨?_, abs_pos.mpr hc⟩
      have hg : Filter.Tendsto (fun r : ℝ => |-(c₀ * lam / 4) * r ^ (2 - Real.pi / θ₀) + c₁|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds |c₁|) := by
        have h1 := (rpow_cont0 (sub_pos.mpr hν2) (-(c₀ * lam / 4))).add_const c₁
        simp only [zero_add] at h1
        exact h1.abs
      refine hg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < r := hr
      have hp := Real.rpow_pos_of_pos hr' (Real.pi / θ₀)
      rw [diff_eq _ lam c₀ c₁ hθ0, show ∀ X : ℝ, |X| / r ^ (Real.pi / θ₀) =
        |X / r ^ (Real.pi / θ₀)| from fun X => by rw [abs_div, abs_of_pos hp]]
      congr 1
      rw [Real.rpow_sub hr', Real.rpow_two]
      field_simp
      try ring
