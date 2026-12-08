import OMAStatements.S_mo_337264
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_337264.main := by
  refine ⟨Real.contDiff_sin, fun x => ⟨Real.abs_sin_le_one x, ?_, ?_⟩, ?_, ?_⟩
  · rw [Real.deriv_sin]; exact Real.abs_cos_le_one x
  · rw [Real.deriv_sin, Real.deriv_cos', abs_neg]; exact Real.abs_sin_le_one x
  · rw [frontier_Ioo zero_lt_one]; simp
  · intro s hs1 hs2 hint
    have hg : IntegrableOn (fun y : ℝ => y ^ (-(2 * s))) (Set.Ioo 0 1) := by
      refine Integrable.mono' (hint.norm.const_mul 2) ?_ ?_
      · exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx.1))).aestronglyMeasurable
          measurableSet_Ioo
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
        have hy0 := hy.1
        have hy1 := hy.2
        have hc := Real.sin_gt_sub_cube hy0
        have h3 : y ^ 3 ≤ y := by nlinarith [mul_pos hy0 hy0]
        have hsin : y / 2 ≤ Real.sin y := by linarith
        have hpow : y ^ (1 + 2 * s) = y * y ^ (2 * s) := by rw [Real.rpow_add hy0, Real.rpow_one]
        have hp2 : 0 < y ^ (2 * s) := Real.rpow_pos_of_pos hy0 _
        simp only [Real.sin_zero, zero_sub, abs_neg, abs_of_pos hy0, hpow, Real.norm_eq_abs,
          abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 _), abs_of_pos (mul_pos hy0 hp2)]
        rw [Real.rpow_neg hy0.le, abs_of_pos (by linarith : 0 < Real.sin y)]
        rw [show 2 * (Real.sin y / (y * y ^ (2 * s))) = (2 * Real.sin y / y) * (y ^ (2 * s))⁻¹ by
          field_simp]
        refine le_mul_of_one_le_left (inv_nonneg.mpr hp2.le) ?_
        rw [le_div_iff₀ hy0]; linarith
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hg
    linarith
