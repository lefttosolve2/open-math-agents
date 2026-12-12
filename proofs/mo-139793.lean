import OMAStatements.S_mo_139793

open OMA.S_mo_139793

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ h a u
  simp [h, mul_assoc]
