import OMAStatements.S_mse_215970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_215970.main := by
  intro G _ N
  constructor
  · intro h
    exact ⟨G ⧸ N, inferInstance, QuotientGroup.mk' N, QuotientGroup.ker_mk' N⟩
  · rintro ⟨H, _, f, rfl⟩
    exact MonoidHom.normal_ker f
