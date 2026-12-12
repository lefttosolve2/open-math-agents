import OMAStatements.S_mse_1256395
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1256395.main := by
  intro p _ G X _ _ _ hG hp
  obtain ⟨x, hx⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card X hp
  exact ⟨x, MulAction.mem_fixedPoints.1 hx⟩
