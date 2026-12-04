import OMAStatements.S_mo_150125
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  constructor
  · fun_prop
  constructor
  · fun_prop
  constructor
  · intro x
    rw [norm_smul]
    have hn : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [hn]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  constructor
  · simp [smul_smul]
  constructor
  · simp [smul_smul]
  · intro x
    rw [map_smul]
