import OMAStatements.S_mse_963870
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_963870.main := by
  rintro ⟨f, hf⟩
  obtain ⟨q, hq⟩ := hf 1
  have h : f q = f (q / 2) + f (q / 2) := by
    rw [← map_add]
    congr 1
    ring
  rw [hq] at h
  omega
