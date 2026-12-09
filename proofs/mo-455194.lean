import OMAStatements.S_mo_455194
import Mathlib

-- Problem: mo-455194
-- Upstream: https://mathoverflow.net/questions/455194
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux455194

theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : (fun x : ℝ => x * |x|) =ᶠ[nhds t] fun x => -(x ^ 2) := by
      filter_upwards [eventually_lt_nhds ht] with x hx
      rw [abs_of_neg hx]; ring
    exact (((hasDerivAt_pow 2 t).neg).congr_of_eventuallyEq h).congr_deriv
      (by rw [abs_of_neg ht]; push_cast; ring)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, mul_zero, abs_zero, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have h : (fun x : ℝ => x * |x|) =ᶠ[nhds t] fun x => x ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      rw [abs_of_pos hx]; ring
    exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq h).congr_deriv
      (by rw [abs_of_pos ht]; push_cast; ring)

end OMA.Aux455194

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  intro ι _ _ hcard
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  refine ⟨fun p i => if i = b then 1 + Real.sqrt |p b - p a| else 1, ?_, ?_, fun t _ => t,
    fun t i => if i = b then t + t * |t| / 4 else t, rfl, by funext i; simp, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    split_ifs
    · fun_prop
    · exact continuous_const
  · intro p i
    dsimp only
    split_ifs
    · positivity
    · exact one_ne_zero
  · intro t
    rw [hasDerivAt_pi]
    intro i
    simp only [sub_self, abs_zero, Real.sqrt_zero, add_zero, ite_self]
    exact hasDerivAt_id t
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hb : (if b = b then t + t * |t| / 4 else t) - (if a = b then t + t * |t| / 4 else t)
        = t * |t| / 4 := by simp [hab]
    by_cases hi : i = b
    · subst hi
      simp only [if_true]
      rw [show t + t * |t| / 4 - (if a = i then t + t * |t| / 4 else t) = t * |t| / 4 by
        simp [hab]]
      have hs : Real.sqrt |t * |t| / 4| = |t| / 2 := by
        rw [abs_div, abs_mul, abs_abs, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        rw [show |t| * |t| / 4 = (|t| / 2) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      rw [hs]
      exact ((hasDerivAt_id t).add ((OMA.Aux455194.hasDerivAt_mul_abs t).div_const 4)).congr_deriv
        (by ring)
    · simp only [hi, if_false]
      exact hasDerivAt_id t
  · intro h
    have := congrFun (congrFun h 2) b
    simp at this
