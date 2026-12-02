import OMAStatements.S_mo_139793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ h a u
  simp only [map_mul, map_inv, h]
  group
