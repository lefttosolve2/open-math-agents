import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1
import Mathlib

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1

open Real Finset MeasureTheory Set

private lemma floor_inv_bound {H : ℝ} (hlo : 74500 ≤ H) (_hhi : H < 300000) :
    1 / (⌊H⌋₊ : ℝ) < (9 / 200 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  have hH0 : 0 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hfl_gt : H - 1 < (⌊H⌋₊ : ℝ) := Nat.sub_one_lt_floor H
  have hfl_ratio : (74499 / 74500 : ℝ) * H ≤ (⌊H⌋₊ : ℝ) := by linarith
  have hfl_pos : (0 : ℝ) < (⌊H⌋₊ : ℝ) := by linarith
  set u : ℝ := (H / 74500) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := rpow_pos_of_pos (by positivity) _
  have hu_ge1 : 1 ≤ u := one_le_rpow (by linarith) (by norm_num)
  have hu_sq : u ^ (2 : ℕ) = (H / 74500) ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast u 2, ← rpow_mul (by positivity)]
    norm_num
  have h74_le : (74500 : ℝ) ≤ (9 / 8 : ℝ) ^ (96 : ℕ) := by norm_num
  have hlog98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (x := (9 / 8 : ℝ)) (by norm_num)
    linarith
  have hlog74 : Real.log 74500 ≤ 12 := by
    have h1 := Real.log_le_log (by norm_num) h74_le
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlogu : Real.log (H / 74500) ≤ 4 * (u - 1) := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have heq : Real.log u = (1 / 4 : ℝ) * Real.log (H / 74500) := by
      dsimp [u]; rw [Real.log_rpow (by positivity)]
    linarith
  have hlogH_le : Real.log H ≤ 12 * u ^ (2 : ℕ) := by
    have hsplit : Real.log H = Real.log 74500 + Real.log (H / 74500) := by
      rw [Real.log_div hH0.ne' (by norm_num)]; ring
    have hquad : (0 : ℝ) ≤ 4 * (u - 1) * (3 * u + 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_rpow_split : (H / 74500) ^ (1 / 2 : ℝ) = H ^ (1 / 2 : ℝ) / (74500 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.div_rpow hH0.le (by norm_num) (1 / 2 : ℝ)
  have hsqrt74 : (272 : ℝ) < (74500 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlogH_bound : Real.log H < (9 / 200 : ℝ) * ((74499 / 74500 : ℝ) * H ^ (1 / 2 : ℝ)) := by
    rw [hu_sq, h_rpow_split] at hlogH_le
    have hpos_s : (0 : ℝ) < (74500 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hpos_h : (0 : ℝ) < H ^ (1 / 2 : ℝ) := rpow_pos_of_pos hH0 _
    have hm1 := (le_div_iff₀ hpos_s).mp (show Real.log H ≤ (12 * H ^ (1 / 2 : ℝ)) / (74500 : ℝ) ^ (1 / 2 : ℝ) by
      simpa [mul_div_assoc] using hlogH_le)
    nlinarith
  have hprod_eq : H * H ^ (-(1 / 2 : ℝ)) = H ^ (1 / 2 : ℝ) := by
    calc H * H ^ (-(1 / 2 : ℝ))
        = H ^ (1 : ℝ) * H ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = H ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hH0 _ _).symm
      _ = H ^ (1 / 2 : ℝ) := by norm_num
  rw [div_lt_iff₀ hfl_pos]
  calc (1 : ℝ)
      = ((Real.log H)⁻¹ * Real.log H) := by rw [inv_mul_cancel₀ hlog_pos.ne']
    _ < (Real.log H)⁻¹ * ((9 / 200 : ℝ) * ((74499 / 74500 : ℝ) * H ^ (1 / 2 : ℝ))) :=
        mul_lt_mul_of_pos_left hlogH_bound (inv_pos.mpr hlog_pos)
    _ = (9 / 200 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * ((74499 / 74500 : ℝ) * H) := by
        rw [← hprod_eq]; ring
    _ ≤ (9 / 200 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * (⌊H⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hfl_ratio (by positivity)

def H1 : Prop :=
  ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      H / (H * Real.log H) ≤
      eulerMascheroniConstant + Real.log (Real.log H) +
        (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) -
        (∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2))

def H2 : Prop :=
  ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) ≤
      (13 / 200 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H3 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H4 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    -(∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1.H3 := by
  intro hm hsc hy2 hyy hRH H hlo hhi
  have h1 := hm H hlo hhi
  have h2 := hsc H hlo hhi
  have h3 := hy2 hRH H hlo hhi
  have h4 := hyy hRH H hlo hhi
  have hfl := floor_inv_bound hlo hhi
  linarith

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1
