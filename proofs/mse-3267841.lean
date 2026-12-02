import OMAStatements.S_mse_3267841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3267841.main := by
  intro K V _ _ _ T h
  have h1 : T * (-(T + 2 • (1 : Module.End K V))) = 1 := by
    have e : T * (-(T + 2 • (1 : Module.End K V))) = -(T ^ 2 + 2 • T + 1) + 1 := by noncomm_ring
    rw [e, h]
    simp
  have h2 : (-(T + 2 • (1 : Module.End K V))) * T = 1 := by
    have e : (-(T + 2 • (1 : Module.End K V))) * T = -(T ^ 2 + 2 • T + 1) + 1 := by noncomm_ring
    rw [e, h]
    simp
  exact ⟨⟨T, -(T + 2 • (1 : Module.End K V)), h1, h2⟩, rfl⟩
