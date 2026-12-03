import OMAStatements.S_mo_150125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_const.smul contDiff_id, contDiff_const.smul contDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro x; rw [smul_smul]; norm_num
  · intro x; rw [smul_smul]; norm_num
  · intro x; exact O.map_smul 2 x
