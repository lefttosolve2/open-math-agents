import OMAStatements.S_mo_231933
import Mathlib

open scoped Topology
open OMA.S_mo_231933 in
theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], fun m hm => ?_, ?_⟩
  · have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℝ) < m * (m+1) := by positivity
    simp only [charge]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one hp]; nlinarith
    · have hq : (0:ℝ) < (m+1) * (m+1+1) := by positivity
      rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hq hp]; nlinarith
    · have : 0 < 6 / ((m:ℝ) * (m+1)) := by positivity
      linarith
  · have h : Filter.Tendsto (fun m : ℕ => 6 / ((m:ℝ) * ((m:ℝ)+1))) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      apply Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := (1:ℝ))).sub h
    have e : charge = fun x : ℕ => 1 - 6 / ((x:ℝ) * ((x:ℝ)+1)) := rfl
    rw [e]; simpa using this
