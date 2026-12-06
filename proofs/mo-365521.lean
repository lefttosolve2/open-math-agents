import OMAStatements.S_mo_365521
import Mathlib

theorem OMA.aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (h : ‖v - u‖ < ‖v + u‖) :
    StrictMonoOn (fun t : ℝ => ‖v + t • u‖) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have h2 : ‖v - u‖ ^ 2 < ‖v + u‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [norm_add_sq_real, norm_sub_sq_real] at h2
  have hK : 0 < inner ℝ v u := by linarith
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_pos (sub_pos.2 hst) hK,
    mul_nonneg (mul_nonneg (sub_pos.2 hst).le (add_nonneg hs.1 ht.1)) (sq_nonneg ‖u‖)]

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h
  have e1 : ∀ t : ℝ, dist b (AffineMap.lineMap c a t) = ‖(c - b) + t • (a - c)‖ := by
    intro t
    rw [dist_comm, dist_eq_norm, AffineMap.lineMap_apply_module']
    congr 1
    abel
  have e2 : c - midpoint ℝ a b = (1/2 : ℝ) • ((c - b) - (a - c)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have e3 : a - b = (c - b) + (a - c) := by abel
  rw [dist_eq_norm, dist_eq_norm, e2, e3, norm_smul] at h
  have h' : ‖(c - b) - (a - c)‖ < ‖(c - b) + (a - c)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
    linarith
  have := OMA.aux (a - c) (c - b) h'
  intro s hs t ht hst
  simp only [e1]
  exact this hs ht hst
