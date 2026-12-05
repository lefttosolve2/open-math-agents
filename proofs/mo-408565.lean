import OMAStatements.S_mo_408565

open MeasureTheory Set Filter
open scoped Topology
namespace D7Volume
open OMA.S_mo_408565

lemma formula (r : ℝ) : V r = max (min r 1) 0 := by
  have hs : {x : ℝ | x ∈ Ioo 0 1 ∧ x < r} = Ioo 0 (min r 1) := by
    ext x
    simp only [mem_setOf_eq, mem_Ioo, lt_min_iff]
    tauto
  rw [V, hs, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.toReal_ofReal']

lemma abs_eq (t : ℝ) : 2 * max t 0 - t = |t| := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, abs_of_nonneg ht]
    ring
  · rw [max_eq_right (le_of_not_ge ht), abs_of_neg (lt_of_not_ge ht)]
    ring

theorem whole : type_of% @OMA.S_mo_408565.main := by
  refine ⟨formula, ?_⟩
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => 2*V t-t) 0 :=
    (h.const_mul 2).sub differentiableAt_id
  have he : (fun t : ℝ => 2*V t-t) =ᶠ[𝓝 0] (abs : ℝ → ℝ) := by
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [formula, min_eq_left ht.le, abs_eq]
  exact not_differentiableAt_abs_zero (he.differentiableAt_iff.mp hd)

end D7Volume

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := D7Volume.whole
