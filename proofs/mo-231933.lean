import OMAStatements.S_mo_231933
import Mathlib

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_231933.charge]; norm_num
  · intro m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [OMA.S_mo_231933.charge]
    push_cast
    have h1 : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one h1]; nlinarith
    · rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_left (by norm_num) h2 h1]; nlinarith
    · have : (0:ℝ) < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
      linarith
  · have h : Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => 6 / ((m : ℝ) * ((m : ℝ) + 1))) Filter.atTop (𝓝 0) :=
      h.const_div_atTop 6
    have h3 := h2.const_sub 1
    simp only [sub_zero] at h3
    exact h3
