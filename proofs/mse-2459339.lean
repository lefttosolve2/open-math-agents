import OMAStatements.S_mse_2459339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2459339.main := by
  intro R _ hR a
  obtain ⟨n, _, hn, h⟩ := hR
  calc -a = (-a) ^ n := (h (-a)).symm
    _ = a ^ n := hn.neg_pow a
    _ = a := h a
