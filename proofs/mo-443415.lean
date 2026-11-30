import OMAStatements.S_mo_443415


namespace LogPotentialAux

open OMA.S_mo_443415 MeasureTheory Metric Filter
open scoped Topology

private noncomputable def cutoff (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * (2 * Real.pi))

private theorem cutoff_pos (n : ℕ) : 0 < cutoff n := Real.exp_pos _

private theorem trunc_eq (n : ℕ) (x y : Plane) :
    (max (Real.toEReal (-(n : ℝ))) (logKernel x y)).toReal =
      Real.log (max (cutoff n) (dist x y)) / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log (cutoff n) / (2 * Real.pi) = -(n : ℝ) := by
    rw [cutoff, Real.log_exp, mul_div_cancel_right₀ _ hπ.ne']
  by_cases hxy : x = y
  · subst y
    rw [logKernel, if_pos rfl, max_bot_right, EReal.toReal_coe, dist_self,
      max_eq_left (cutoff_pos n).le]
    exact hlog.symm
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hmax : Real.log (max (cutoff n) (dist x y)) / (2 * Real.pi) =
        max (Real.log (cutoff n) / (2 * Real.pi)) (Real.log (dist x y) / (2 * Real.pi)) := by
      rcases le_total (cutoff n) (dist x y) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right
          (Real.log_le_log (cutoff_pos n) h) hπ.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right
          (Real.log_le_log hd h) hπ.le)]
    rw [hmax, hlog]
    simp only [logKernel, if_neg hxy]
    rcases le_total (-(n : ℝ)) (Real.log (dist x y) / (2 * Real.pi)) with h | h
    · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h), EReal.toReal_coe]
    · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h), EReal.toReal_coe]

private theorem contKernel (n : ℕ) {f : Plane → ℝ} (hf : Continuous f) :
    Continuous fun x => Real.log (max (cutoff n) (f x)) / (2 * Real.pi) := by
  exact ((continuous_const.max hf).log fun x =>
    ((cutoff_pos n).trans_le (le_max_left _ _)).ne').div_const _

private theorem truncate_integral_cont (μ : Measure Plane) [IsLocallyFiniteMeasure μ]
    (c : Plane) (r : ℝ) (n : ℕ) :
    Continuous fun x => ∫ y in ball c r,
      (max (Real.toEReal (-(n : ℝ))) (logKernel x y)).toReal ∂μ := by
  simp_rw [trunc_eq]
  letI : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply continuous_iff_continuousAt.mpr
  intro x
  let C := Real.log (max (cutoff n) (dist x c + 1 + r)) / (2 * Real.pi)
  refine continuousAt_of_dominated (bound := fun _ => |C| + n) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun z => (contKernel n (f := fun y => dist z y) (continuous_const.dist continuous_id)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hπ : 0 < 2 * Real.pi := by positivity
    have hdist : dist z y ≤ dist x c + 1 + r := by
      have h₁ := dist_triangle z x y
      have h₂ := dist_triangle x c y
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      rw [dist_comm y c] at hy'
      linarith
    have hlow : -(n : ℝ) ≤ Real.log (max (cutoff n) (dist z y)) / (2 * Real.pi) := by
      rw [← show Real.log (cutoff n) / (2 * Real.pi) = -(n : ℝ) by
        rw [cutoff, Real.log_exp, mul_div_cancel_right₀ _ hπ.ne']]
      exact div_le_div_of_nonneg_right (Real.log_le_log (cutoff_pos n) (le_max_left _ _)) hπ.le
    have hhigh : Real.log (max (cutoff n) (dist z y)) / (2 * Real.pi) ≤ C :=
      div_le_div_of_nonneg_right (Real.log_le_log ((cutoff_pos n).trans_le (le_max_left _ _))
        (max_le_max le_rfl hdist)) hπ.le
    have hn : (0 : ℝ) ≤ n := by positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg C, le_abs_self C]
  · exact Eventually.of_forall fun y =>
      (contKernel n (f := fun z => dist z y) (continuous_id.dist continuous_const)).continuousAt

theorem result : type_of% @OMA.S_mo_443415.main := by
  intro u μ _ hμ c r hr
  unfold potential
  apply upperSemicontinuous_iInf
  intro n
  exact (continuous_coe_real_ereal.comp (truncate_integral_cont μ c r n)).upperSemicontinuous

end LogPotentialAux

theorem OMA.solution : type_of% @OMA.S_mo_443415.main := by
  exact LogPotentialAux.result
