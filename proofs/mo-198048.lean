import OMAStatements.S_mo_198048
import Mathlib

open MeasureTheory Polynomial
open scoped Pointwise

namespace OMA.Sol_mo_198048

abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem vol_ball (r : ℝ) (hr : 0 ≤ r) :
    OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) r) = r ^ 2 * Real.pi := by
  unfold OMA.S_mo_198048.vol
  rw [EuclideanSpace.volume_closedBall_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]

theorem steiner (R : ℝ) (hR : 0 ≤ R) :
    OMA.S_mo_198048.IsSteinerPolynomial (Metric.closedBall (0 : E2) R)
      (C Real.pi * (X + C R) ^ 2) := by
  intro t ht
  rw [smul_closedBall t (0 : E2) zero_le_one, smul_zero,
    closedBall_add_closedBall hR (by positivity), add_zero, vol_ball _ (by positivity)]
  simp [Real.norm_eq_abs, abs_of_nonneg ht]
  ring

theorem W1 (R : ℝ) (hR : 0 ≤ R) :
    OMA.S_mo_198048.W 1 (Metric.closedBall (0 : E2) R) = Real.pi * R := by
  have hs := steiner R hR
  have h : ∃ p : Polynomial ℝ, OMA.S_mo_198048.IsSteinerPolynomial
      (Metric.closedBall (0 : E2) R) p := ⟨_, hs⟩
  unfold OMA.S_mo_198048.W
  rw [dif_pos h]
  have hp : Classical.choose h = C Real.pi * (X + C R) ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ici_infinite (0 : ℝ))
    intro t ht
    have h1 := Classical.choose_spec h t ht
    have h2 := hs t ht
    show _ = _
    rw [← h1, ← h2]
  rw [hp]
  have : (C Real.pi * (X + C R) ^ 2 : Polynomial ℝ) =
      C Real.pi * X ^ 2 + C (2 * Real.pi * R) * X + C (Real.pi * R ^ 2) := by
    simp only [map_mul, map_pow, C_ofNat]; ring
  rw [this, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring

end OMA.Sol_mo_198048

open OMA.Sol_mo_198048 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro hmain
  obtain ⟨f, hpos, hf⟩ := hmain 2 1 (by norm_num)
  have hfp := hpos Real.pi Real.pi_pos
  set h : ℝ := min (1 / 2) (f Real.pi / (2 * Real.pi)) with hh
  have hh0 : 0 < h := lt_min (by norm_num) (by positivity)
  have hh1 : h ≤ 1 / 2 := min_le_left _ _
  have hh2 : h ≤ f Real.pi / (2 * Real.pi) := min_le_right _ _
  set R : ℝ := (1 - h ^ 2) / (2 * h) with hR
  set S : ℝ := (1 + h ^ 2) / (2 * h) with hS
  have hR0 : 0 < R := by
    rw [hR]; apply div_pos _ (by positivity); nlinarith
  have hS0 : 0 < S := by rw [hS]; positivity
  have hRS : R ≤ S := by
    rw [hR, hS]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have hSR : S - R = h := by
    rw [hR, hS]; field_simp; ring
  have hsq : S ^ 2 - R ^ 2 = 1 := by
    rw [hR, hS]; field_simp; ring
  have body : ∀ r : ℝ, 0 < r →
      OMA.S_mo_198048.IsConvexBody (Metric.closedBall (0 : E2) r) := by
    intro r hr
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩⟩
    rw [interior_closedBall _ hr.ne']
    exact Metric.mem_ball_self hr
  have hvK := vol_ball R hR0.le
  have hvL := vol_ball S hS0.le
  have key := hf (Metric.closedBall 0 R) (Metric.closedBall 0 S) (body R hR0) (body S hS0)
    (Metric.closedBall_subset_closedBall hRS) (by
      rw [hvK, hvL]
      have : R ^ 2 < S ^ 2 := by nlinarith
      nlinarith [Real.pi_pos])
  rw [hvK, hvL, W1 R hR0.le, W1 S hS0.le] at key
  have e1 : S ^ 2 * Real.pi - R ^ 2 * Real.pi = Real.pi := by
    have : S ^ 2 * Real.pi - R ^ 2 * Real.pi = (S ^ 2 - R ^ 2) * Real.pi := by ring
    rw [this, hsq, one_mul]
  have e2 : Real.pi * S - Real.pi * R = Real.pi * h := by
    rw [← hSR]; ring
  rw [e1, e2] at key
  have : Real.pi * h ≤ f Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_left hh2 Real.pi_pos.le
    calc Real.pi * h ≤ Real.pi * (f Real.pi / (2 * Real.pi)) := this
      _ = f Real.pi / 2 := by field_simp
  linarith
