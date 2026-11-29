import OMAStatements.S_mo_157561

open OMA.S_mo_157561 MeasureTheory ProbabilityTheory

private theorem clipped_integral {v : NNReal} (hv : v ≠ 0) :
    (∫ x, clip x * clip x ∂gaussianReal 0 v) < 1 := by
  have hm : Continuous (fun x => clip x * clip x) := by
    unfold clip
    fun_prop
  have hclip (x : ℝ) : |clip x| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hb (x : ℝ) : clip x * clip x ≤ 1 := by
    have h := abs_mul (clip x) (clip x)
    have h' : |clip x| * |clip x| ≤ 1 * 1 :=
      mul_le_mul (hclip x) (hclip x) (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (clip x * clip x)]
  have hi : Integrable (fun x => clip x * clip x) (gaussianReal 0 v) :=
    Integrable.of_bound hm.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
        exact hb x)
  have hp : 0 < ∫ x, 1 - clip x * clip x ∂gaussianReal 0 v := by
    apply (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hb x))
      ((integrable_const (1 : ℝ)).sub hi)).mpr
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support (fun x => 1 - clip x * clip x) := by
      intro x hx
      change 1 - clip x * clip x ≠ 0
      have he : clip x = x := by simp [clip, min_eq_right hx.2.le, max_eq_right hx.1.le]
      rw [he]
      exact ne_of_gt (by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1 + x)])
    have hmeas : 0 < gaussianReal 0 v (Set.Ioo (-1 : ℝ) 1) := by
      apply pos_iff_ne_zero.mpr
      intro he
      have he' := (gaussianReal_absolutelyContinuous' 0 hv) he
      norm_num [Real.volume_Ioo] at he'
    exact hmeas.trans_le (measure_mono hsub)
  rw [integral_sub (integrable_const _) hi, integral_const] at hp
  simpa using (sub_pos.mp (by simpa using hp : 0 < 1 - ∫ x, clip x * clip x ∂gaussianReal 0 v))

theorem OMA.solution : type_of% @OMA.S_mo_157561.main := by
  let u : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
  have hu : sample u = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sample, clip, u, Matrix.one_apply, Fin.sum_univ_two]
  refine ⟨u, hu, hu ▸ Matrix.PosDef.one, ?_⟩
  intro S hS h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) (h.trans hu)
  have hp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    hS.posSemidef (i := 0)
  have hm : Continuous (fun x => clip x * clip x) := by unfold clip; fun_prop
  have hh : gamma S 0 0 = ∫ x, clip x * clip x ∂gaussianReal 0 (S 0 0).toNNReal := by
    change (∫ x, clip (x 0) * clip (x 0) ∂multivariateGaussian 0 S) = _
    rw [show (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) 0 from rfl, ← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable (f := fun x => clip x * clip x)
      hm.measurable.aestronglyMeasurable).symm
  have hv : (S 0 0).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hS.diag_pos)
  have hlt := clipped_integral hv
  rw [← hh] at hlt
  exact (ne_of_lt hlt) (by simpa using he)