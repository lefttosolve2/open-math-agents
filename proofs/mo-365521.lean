import OMAStatements.S_mo_365521
import Mathlib

/-!
Put u = a - c and w = b - c. The hypothesis on the midpoint is equivalent to inner u w < 0.
The squared distance from b to c + t u is g t = |w|^2 - 2 t inner w u + t^2 |u|^2, and for
0 <= s < t we have g t - g s = (t - s) (-2 inner u w + (t + s) |u|^2) > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h s hs t _ hst
  have hd : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = ‖x - y‖ := fun x y => dist_eq_norm x y
  have hm : midpoint ℝ a b = (1/2 : ℝ) • (a + b) := by
    rw [midpoint_eq_smul_add]; norm_num
  have h1 : c - midpoint ℝ a b = (-(1/2 : ℝ)) • ((a - c) + (b - c)) := by
    rw [hm]; module
  have h2 : a - b = (a - c) - (b - c) := (sub_sub_sub_cancel_right a b c).symm
  rw [hd, hd, h1, h2] at h
  have hsq := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [norm_smul, div_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real (a - c) (b - c)] at hsq
  have key : inner ℝ (a - c) (b - c) < 0 := by
    have e : ‖(-(1/2 : ℝ))‖ ^ 2 = 1/4 := by
      rw [Real.norm_eq_abs, sq_abs]; norm_num
    rw [e] at hsq
    linarith
  have hl : ∀ r : ℝ, dist b (AffineMap.lineMap c a r) = ‖(b - c) - r • (a - c)‖ := by
    intro r
    rw [hd, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    congr 1
    module
  have hg : ∀ r : ℝ, ‖(b - c) - r • (a - c)‖ ^ 2
      = ‖b - c‖ ^ 2 - 2 * r * inner ℝ (a - c) (b - c) + r ^ 2 * ‖a - c‖ ^ 2 := by
    intro r
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm (a - c) (b - c)]
    ring
  show dist b _ < dist b _
  rw [hl, hl]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [hg, hg]
  have hts := sub_pos.2 hst
  have hs0 : (0 : ℝ) ≤ s := hs.1
  nlinarith [mul_pos hts (neg_pos.2 key),
    mul_nonneg (mul_nonneg hts.le (add_nonneg hs0 (hs0.trans hst.le))) (sq_nonneg ‖a - c‖)]
