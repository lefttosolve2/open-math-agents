import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H4_R1

open Real MeasureTheory Set Filter Topology

private lemma robinErrBound_le_decay {T : ℝ} (hT : 3 ≤ T) :
    ((eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (T ^ (-(1 / 2 : ℝ)) * (Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹)) +
    Real.log (2 * Real.pi) * (T⁻¹ * (Real.log T)⁻¹)) ≤ 18 * T ^ (-(1 / 2 : ℝ)) + 7 * T⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hlog1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt hT0).mpr (Real.exp_one_lt_three.trans_le hT)
  have hlog_pos : 0 < Real.log T := by linarith
  have hv_le1 : (Real.log T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1.le
  have hv2_le1 : ((Real.log T) ^ 2)⁻¹ ≤ 1 := by
    rw [← inv_pow]; nlinarith [inv_nonneg.mpr hlog_pos.le, hv_le1]
  have hc_le3 : eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ 3 := by
    have hg : eulerMascheroniConstant < 1 := Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    have hp : 0 < Real.log (4 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    linarith
  have hbr_le6 : (Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹) ≤ 6 := by
    nlinarith [inv_nonneg.mpr hlog_pos.le, hv_le1, hv2_le1]
  have hpart1 : (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (T ^ (-(1 / 2 : ℝ)) * (Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹)) ≤
      18 * T ^ (-(1 / 2 : ℝ)) := by
    have heq : T ^ (-(1 / 2 : ℝ)) * (Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹) =
        T ^ (-(1 / 2 : ℝ)) * ((Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹)) := by ring
    rw [heq]
    by_cases hcn : eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ 0
    · have hp : 0 ≤ T ^ (-(1 / 2 : ℝ)) * ((Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹)) := by positivity
      have hm := mul_nonpos_of_nonpos_of_nonneg hcn hp
      have h18 : 0 ≤ 18 * T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
    · push_neg at hcn
      calc _ ≤ 3 * (T ^ (-(1 / 2 : ℝ)) * ((Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹))) :=
            mul_le_mul_of_nonneg_right hc_le3 (by positivity)
        _ ≤ 3 * (T ^ (-(1 / 2 : ℝ)) * 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr_le6 (by positivity)) (by norm_num)
        _ = 18 * T ^ (-(1 / 2 : ℝ)) := by ring
  have h2pi_le7 : Real.log (2 * Real.pi) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (x := 2 * Real.pi) (by positivity)
    linarith [Real.pi_lt_four]
  have hpart2 : Real.log (2 * Real.pi) * (T⁻¹ * (Real.log T)⁻¹) ≤ 7 * T⁻¹ := by
    have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    calc _ ≤ 7 * (T⁻¹ * (Real.log T)⁻¹) := mul_le_mul_of_nonneg_right h2pi_le7 (by positivity)
      _ ≤ 7 * (T⁻¹ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le1 (by positivity)) (by norm_num)
      _ = 7 * T⁻¹ := by ring
  linarith

def H1 : Prop :=
  RiemannHypothesis → ∀ H T : ℝ, 74500 ≤ H → H < 300000 → H < T →
    -(∫ t in Ioc H T, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      ((eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
    Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)) + ((eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (T ^ (-(1 / 2 : ℝ)) * (Real.log T)⁻¹ * (1 + (Real.log T)⁻¹ + 4 * ((Real.log T) ^ 2)⁻¹)) +
    Real.log (2 * Real.pi) * (T⁻¹ * (Real.log T)⁻¹))

def H2 : Prop :=
  ∀ H : ℝ, 3 ≤ H →
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) (Ioi H)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1.H4 := by
  intro htrunc hint hRH H hlo hhi
  let rebH : ℝ := ((eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
    Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹))
  let f : ℝ → ℝ := fun t => (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
  let s : ℕ → Set ℝ := fun n => Ioc H (H + (n : ℝ) + 1)
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_Ioc
  have hs_mono : Monotone s := fun a b hab => Ioc_subset_Ioc_right (by
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith)
  have hs_union : (⋃ n : ℕ, s n) = Ioi H := by
    ext x; simp only [mem_iUnion, s, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨⌊x - H⌋₊, hx, by linarith [Nat.lt_floor_add_one (x - H)]⟩⟩
  have hint_u : IntegrableOn f (⋃ n, s n) := by rw [hs_union]; exact hint H (by linarith)
  have ht_neg : Tendsto (fun n : ℕ => -(∫ t in s n, f t)) atTop (𝓝 (-(∫ t in Ioi H, f t))) := by
    have ht := MeasureTheory.tendsto_setIntegral_of_monotone hs_meas hs_mono hint_u
    rw [hs_union] at ht; exact ht.neg
  have h_add : Tendsto (fun n : ℕ => H + (n : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_left atTop H tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have ht_rpow : Tendsto (fun n : ℕ => 18 * (H + (n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h_add).const_mul 18
  have ht_inv : Tendsto (fun n : ℕ => 7 * (H + (n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h_add).const_mul 7
  have ht_rhs : Tendsto (fun n : ℕ => rebH + (18 * (H + (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) + 7 * (H + (n : ℝ) + 1)⁻¹))
      atTop (𝓝 rebH) := by
    simpa using tendsto_const_nhds.add (ht_rpow.add ht_inv)
  have hbound : ∀ n : ℕ, -(∫ t in s n, f t) ≤
      rebH + (18 * (H + (n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) + 7 * (H + (n : ℝ) + 1)⁻¹) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlt : H < H + (n : ℝ) + 1 := by linarith
    have htr := htrunc hRH H (H + (n : ℝ) + 1) hlo hhi hlt
    have hdec := robinErrBound_le_decay (T := H + (n : ℝ) + 1) (by linarith)
    dsimp [rebH]
    linarith
  exact le_of_tendsto_of_tendsto ht_neg ht_rhs (Eventually.of_forall hbound)

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H4_R1
