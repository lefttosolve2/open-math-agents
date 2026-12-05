import OMAStatements.S_mo_334058

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨by simp, by simpa using (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume), ?_⟩
  rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp
