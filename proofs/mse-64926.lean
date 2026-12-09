import OMAStatements.S_mse_64926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_64926.main := by
  intro h
  have key : ∀ g n : QuaternionGroup 2, g * n * g⁻¹ = n ∨ g * n * g⁻¹ = n⁻¹ := by decide
  have hab := h (QuaternionGroup 2) (fun H => ⟨fun n hn g => by
      rcases key g n with e | e
      · rw [e]
        exact hn
      · rw [e]
        exact H.inv_mem hn⟩) (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
  exact absurd hab (by decide)
