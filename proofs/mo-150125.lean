import OMAStatements.S_mo_150125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_id.const_smul (2 : ℝ), contDiff_id.const_smul (1 / 2 : ℝ), fun x => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h2 : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
      rw [norm_smul]
      norm_num
    rw [h2]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨by linarith, by linarith⟩
  · rw [smul_smul]
    norm_num
  · rw [smul_smul]
    norm_num
  · exact O.map_smul 2 x
