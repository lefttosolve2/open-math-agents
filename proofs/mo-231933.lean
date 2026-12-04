import OMAStatements.S_mo_231933
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_231933.charge
    norm_num
  · intro m hm
    have h2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hpos : (0:ℝ) < (m:ℝ) * ((m:ℝ) + 1) := by positivity
    have hpos2 : (0:ℝ) < ((m:ℝ) + 1) * ((m:ℝ) + 1 + 1) := by positivity
    unfold OMA.S_mo_231933.charge
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · have : 6 / ((m:ℝ) * ((m:ℝ) + 1)) ≤ 1 := by
        rw [div_le_one hpos]
        nlinarith
      linarith
    · have : 6 / (((m:ℝ) + 1) * ((m:ℝ) + 1 + 1)) < 6 / ((m:ℝ) * ((m:ℝ) + 1)) := by
        apply div_lt_div_of_pos_left (by norm_num) hpos
        nlinarith
      linarith
    · have : 0 < 6 / ((m:ℝ) * ((m:ℝ) + 1)) := by positivity
      linarith
  · have h1 : Filter.Tendsto (fun m : ℕ => (m:ℝ) * ((m:ℝ) + 1)) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (6:ℝ) / ((m:ℝ) * ((m:ℝ) + 1))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    have h3 : Filter.Tendsto (fun m : ℕ => (1:ℝ) - 6 / ((m:ℝ) * ((m:ℝ) + 1))) Filter.atTop
        (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    exact h3
