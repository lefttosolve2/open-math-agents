import OMAStatements.S_mo_198048
import Mathlib

namespace OMA.P198

open MeasureTheory Polynomial
open scoped Pointwise

theorem vol_cb (r : ℝ) (hr : 0 ≤ r) :
    OMA.S_mo_198048.vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = Real.pi * r ^ 2 := by
  unfold OMA.S_mo_198048.vol
  rw [EuclideanSpace.volume_closedBall_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem steiner_cb (r : ℝ) (hr : 0 ≤ r) :
    OMA.S_mo_198048.IsSteinerPolynomial (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
      (C Real.pi * X ^ 2 + C (2 * Real.pi * r) * X + C (Real.pi * r ^ 2)) := by
  intro t ht
  rw [smul_unitClosedBall, Real.norm_eq_abs, abs_of_nonneg ht,
    closedBall_add_closedBall hr ht, add_zero, vol_cb _ (by linarith)]
  simp
  ring

theorem W1_cb (r : ℝ) (hr : 0 ≤ r) :
    OMA.S_mo_198048.W 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = Real.pi * r := by
  unfold OMA.S_mo_198048.W
  have hex : ∃ p : Polynomial ℝ, OMA.S_mo_198048.IsSteinerPolynomial
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) p := ⟨_, steiner_cb r hr⟩
  rw [dif_pos hex]
  have hp := Classical.choose_spec hex
  have heq : Classical.choose hex =
      C Real.pi * X ^ 2 + C (2 * Real.pi * r) * X + C (Real.pi * r ^ 2) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ici_infinite (0:ℝ))
    intro t ht
    show _ = _
    rw [← hp t ht, ← steiner_cb r hr t ht]
  rw [heq, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring

theorem cb_body (r : ℝ) (hr : 0 < r) :
    OMA.S_mo_198048.IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  rw [interior_closedBall _ hr.ne']
  exact ⟨0, Metric.mem_ball_self hr⟩

end OMA.P198

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro h
  obtain ⟨f, hfpos, hf⟩ := h 2 1 (by norm_num)
  have hf1 := hfpos Real.pi Real.pi_pos
  set s : ℝ := min (1/2) (f Real.pi / (2 * Real.pi)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hf1 (by positivity))
  have hs1 : s ≤ 1/2 := min_le_left _ _
  have hs2 : s ≤ f Real.pi / (2 * Real.pi) := min_le_right _ _
  set r : ℝ := (1/s - s)/2 with hr
  set R : ℝ := (1/s + s)/2 with hR
  have hinv : 2 ≤ 1/s := by rw [le_div_iff₀ hs0]; linarith
  have hr0 : 0 < r := by rw [hr]; linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have hrR : r ≤ R := by rw [hr, hR]; linarith
  have hRr : R - r = s := by rw [hr, hR]; ring
  have hss : s * (1/s) = 1 := by field_simp
  have hRr2 : R ^ 2 - r ^ 2 = 1 := by
    rw [hr, hR]; nlinarith
  have key := hf (Metric.closedBall 0 r) (Metric.closedBall 0 R) (OMA.P198.cb_body r hr0)
    (OMA.P198.cb_body R hR0) (Metric.closedBall_subset_closedBall hrR)
  rw [OMA.P198.vol_cb r hr0.le, OMA.P198.vol_cb R hR0.le, OMA.P198.W1_cb r hr0.le,
    OMA.P198.W1_cb R hR0.le] at key
  have e1 : Real.pi * R ^ 2 - Real.pi * r ^ 2 = Real.pi := by
    have : Real.pi * R ^ 2 - Real.pi * r ^ 2 = Real.pi * (R ^ 2 - r ^ 2) := by ring
    rw [this, hRr2, mul_one]
  have k2 := key (by nlinarith [Real.pi_pos])
  rw [e1] at k2
  have e2 : Real.pi * R - Real.pi * r = Real.pi * s := by rw [← hRr]; ring
  rw [e2] at k2
  have : Real.pi * s ≤ f Real.pi / 2 := by
    calc Real.pi * s ≤ Real.pi * (f Real.pi / (2 * Real.pi)) := by
          exact mul_le_mul_of_nonneg_left hs2 Real.pi_pos.le
      _ = f Real.pi / 2 := by field_simp
  linarith
