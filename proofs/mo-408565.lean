import OMAStatements.S_mo_408565

/-!
# mo-408565: the distribution function of the uniform law is not differentiable at `0`

`{x ∈ (0, 1) : x < r}` is `(0, min r 1)` for `r > 0` and empty otherwise, so `V r = max (min r 1) 0`.
Near `0`, `V r = max r 0 = (r + |r|)/2`. If `V` were differentiable at `0`, so would be
`|r| = 2 V r - r`, contradicting `not_differentiableAt_abs_zero`.
-/

-- Problem: MathOverflow 408565
-- Credit: @SulkBash

open OMA.S_mo_408565 MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, V r = max (min r 1) 0 := by
    intro r
    unfold V
    by_cases hr : 0 < r
    · have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
        tauto
      have hm : 0 ≤ min r 1 := le_min hr.le zero_le_one
      rw [hset, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hm, max_eq_left hm]
    · push Not at hr
      have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        intro ⟨⟨h0, _⟩, hxr⟩
        linarith
      rw [hset, measure_empty, ENNReal.toReal_zero, max_eq_right (by simp [hr])]
  refine ⟨hV, fun hd => not_differentiableAt_abs_zero ?_⟩
  have heq : (fun r : ℝ => |r|) =ᶠ[nhds 0] fun r => 2 * V r - r := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with r hr
    rw [hV, min_eq_left (by linarith [hr.2])]
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hd2 : DifferentiableAt ℝ (fun r => 2 * V r - r) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  exact (heq.differentiableAt_iff).mpr hd2
