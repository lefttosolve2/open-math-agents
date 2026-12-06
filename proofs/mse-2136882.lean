import OMAStatements.S_mse_2136882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2136882.main := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨n, hn⟩ := hs (f 0 - 1)
  have h := hf.monotone (Nat.zero_le n)
  linarith
