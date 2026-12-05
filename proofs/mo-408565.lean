import OMAStatements.S_mo_408565
import Mathlib
open OMA.S_mo_408565 Set Filter
open scoped Topology
private lemma volform (r : ℝ) : V r = max (min r 1) 0 := by
  have e : {x : ℝ | x ∈ Ioo 0 1 ∧ x < r} = Ioo 0 (min r 1) := by
    ext x
    simp only [mem_setOf_eq, mem_Ioo, lt_min_iff]
    tauto
  rw [V, e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  refine ⟨volform, ?_⟩
  intro h
  have hn : DifferentiableAt ℝ V (-(0:ℝ)) := by simpa using h
  have hg : DifferentiableAt ℝ (fun x : ℝ => -x) 0 := differentiableAt_id.neg
  have hh : DifferentiableAt ℝ (fun x : ℝ => V x + V (-x)) 0 := h.add (hn.comp 0 hg)
  have eqv : (fun x : ℝ => |x|) =ᶠ[𝓝 0] (fun x : ℝ => V x + V (-x)) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with x hx
    rw [volform, volform, min_eq_left hx.2.le, min_eq_left (by linarith [hx.1] : -x ≤ 1)]
    rcases le_total 0 x with hp | hp
    · rw [abs_of_nonneg hp, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), add_zero]
    · rw [abs_of_nonpos hp, max_eq_right hp, max_eq_left (neg_nonneg.mpr hp), zero_add]
  exact not_differentiableAt_abs_zero (hh.congr_of_eventuallyEq eqv)
