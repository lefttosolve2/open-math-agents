import OMAStatements.S_mse_361443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_361443.main := by
  intro R _
  exact ⟨Int.castRingHom R, fun ψ => RingHom.ext_int ψ _⟩
