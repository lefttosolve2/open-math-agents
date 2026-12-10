import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1
import Mathlib

/-!
# Unified 1D Rosser–Schoenfeld–Mertens Upper Beam for `Lagarias H4.R2.H4.R1.H1`

Decomposes the upper `74,500 ≤ H` prime benchmark onto the exact Rosser–Schoenfeld–Mertens
1D Chebyshev beam (`54/25 + 3/40 + 1/40 = 113/50`):
* `H1`: unconditional Rosser–Schoenfeld–Mertens prime-reciprocal collapse for all `3 ≤ H`.
* `H2`: conditional prime-power Chebyshev gap `Y_2(1, H) ≤ (54/25) · H^(-1/2) / log H` for `300,000 ≤ H`.
* `H3`: compact finite real window `74,500 ≤ H < 300,000`.
* `H4`: conditional `n = 1` weighted `ψ`-error tail `-Y_y(1, H) ≤ (3/40) · H^(-1/2) / log H` for `300,000 ≤ H`.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1

open Real Finset Set MeasureTheory

private lemma inv_floor_lt_quarter_tenth {H : ℝ} (hH : 300000 ≤ H) :
    1 / (⌊H⌋₊ : ℝ) < (1 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos hH1
  have hfl_gt : H - 1 < (⌊H⌋₊ : ℝ) := Nat.sub_one_lt_floor H
  have hfl_pos : (0 : ℝ) < (⌊H⌋₊ : ℝ) := by linarith
  have hfl_ratio : (299999 / 300000 : ℝ) * H ≤ (⌊H⌋₊ : ℝ) := by linarith
  set u : ℝ := (H / 300000) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := rpow_pos_of_pos (by positivity) _
  have hu_ge1 : 1 ≤ u := one_le_rpow (by linarith) (by norm_num)
  have hu_sq : u ^ (2 : ℕ) = (H / 300000) ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast u 2, ← rpow_mul (by positivity)]
    norm_num
  have h300k_le : (300000 : ℝ) ≤ (9 / 8 : ℝ) ^ (108 : ℕ) := by norm_num
  have hlog98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (x := (9 / 8 : ℝ)) (by norm_num)
    linarith
  have hlog300k : Real.log 300000 ≤ 27 / 2 := by
    have h1 := Real.log_le_log (by norm_num) h300k_le
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlogu : Real.log (H / 300000) ≤ 4 * (u - 1) := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have heq : Real.log u = (1 / 4 : ℝ) * Real.log (H / 300000) := by
      dsimp [u]; rw [Real.log_rpow (by positivity)]
    linarith
  have hlogH_le : Real.log H ≤ (27 / 2 : ℝ) * u ^ (2 : ℕ) := by
    have hsplit : Real.log H = Real.log 300000 + Real.log (H / 300000) := by
      rw [Real.log_div hH0.ne' (by norm_num)]; ring
    have hquad : (0 : ℝ) ≤ (u - 1) * ((27 / 2 : ℝ) * u + 19 / 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_rpow_split : (H / 300000) ^ (1 / 2 : ℝ) = H ^ (1 / 2 : ℝ) / (300000 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.div_rpow hH0.le (by norm_num) (1 / 2 : ℝ)
  have hsqrt300k : (547 : ℝ) < (300000 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlogH_bound : Real.log H < (1 / 40 : ℝ) * ((299999 / 300000 : ℝ) * H ^ (1 / 2 : ℝ)) := by
    rw [hu_sq, h_rpow_split] at hlogH_le
    have hpos_s : (0 : ℝ) < (300000 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hpos_h : (0 : ℝ) < H ^ (1 / 2 : ℝ) := rpow_pos_of_pos hH0 _
    have hm1 := (le_div_iff₀ hpos_s).mp (show Real.log H ≤ ((27 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) / (300000 : ℝ) ^ (1 / 2 : ℝ) by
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
    _ < (Real.log H)⁻¹ * ((1 / 40 : ℝ) * ((299999 / 300000 : ℝ) * H ^ (1 / 2 : ℝ))) :=
        mul_lt_mul_of_pos_left hlogH_bound (inv_pos.mpr hlog_pos)
    _ = (1 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * ((299999 / 300000 : ℝ) * H) := by
        rw [← hprod_eq]; ring
    _ ≤ (1 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * (⌊H⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hfl_ratio (by positivity)

def H1 : Prop :=
  ∀ H : ℝ, 3 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      H / (H * Real.log H) ≤
      eulerMascheroniConstant + Real.log (Real.log H) +
        (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) -
        (∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2))

def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 300000 ≤ H →
    (∫ t in Ioi H, (Chebyshev.psi t - Chebyshev.theta t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (54 / 25 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H3 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H → H < 300000 →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

def H4 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 300000 ≤ H →
    -(∫ t in Ioi H, (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)) ≤
      (3 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1.H1 := by
  intro h_mert h_y2 h_win h_yy hRH H hH
  by_cases h300 : H < 300000
  · exact h_win hRH H hH h300
  · have hge : 300000 ≤ H := le_of_not_gt h300
    have hm := h_mert H (by linarith)
    have hy2 := h_y2 hRH H hge
    have hyy := h_yy hRH H hge
    have hfl := inv_floor_lt_quarter_tenth hge
    linarith

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1
