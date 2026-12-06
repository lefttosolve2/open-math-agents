import OMAStatements.S_mse_2329900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2329900.main := by
  intro K V _ _ _ _ T hT
  have e1 : (1 - T) * (1 + T + T ^ 2) = 1 - T ^ 3 := by noncomm_ring
  have e2 : (1 + T + T ^ 2) * (1 - T) = 1 - T ^ 3 := by noncomm_ring
  rw [hT, sub_zero] at e1 e2
  exact ⟨⟨⟨1 - T, 1 + T + T ^ 2, e1, e2⟩, rfl⟩, e1, e2⟩
