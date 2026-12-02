import OMAStatements.S_mo_350878
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have := (h ℂ 0).2 (by
    intro z v hv hz
    simp only [map_zero, add_zero, zero_apply] at hz
    rcases smul_eq_zero.mp hz.symm with rfl | hv'
    · simp
    · exact absurd hv' hv) 1 one_pos
  simp [NormedSpace.exp_zero] at this
