import OMAStatements.S_mse_1692557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1692557.main := by
  intro R _ _ h
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨u, hu⟩ := (h a 1 ha one_ne_zero).symm
  refine ⟨↑u⁻¹, ?_⟩
  rw [← hu, one_mul, Units.mul_inv]
