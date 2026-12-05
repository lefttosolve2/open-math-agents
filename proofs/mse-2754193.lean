import OMAStatements.S_mse_2754193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2754193.main := by
  intro G _ _ H
  refine ⟨fun n hn g => ?_⟩
  have hc : g * n = n * g := (IsCyclic.commGroup (α := G)).mul_comm g n
  rw [hc, mul_inv_cancel_right]
  exact hn
