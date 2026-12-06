import OMAStatements.S_mo_408565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    rw [OMA.S_mo_408565.V, hset, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']
  refine ⟨hV, fun hd => ?_⟩
  have h2 : DifferentiableAt ℝ (fun r => 2 * OMA.S_mo_408565.V r - r) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  apply not_differentiableAt_abs_zero
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with r hr
  rw [hV]
  rcases le_total r 0 with h | h
  · rw [min_eq_left (by linarith [hr.2]), max_eq_right h, abs_of_nonpos h]; ring
  · rw [min_eq_left (by linarith [hr.2]), max_eq_left h, abs_of_nonneg h]; ring
