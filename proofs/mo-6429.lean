import OMAStatements.S_mo_6429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro h
  obtain ⟨A, hA⟩ := h id 2
  have h0 := hA 0 0
  have h1 := hA 1 1
  simp [Matrix.adjugate_fin_two] at h0 h1
  norm_num at h0 h1
  have : (1:ℂ) = 4 := by rw [← h0, ← h1]; ring
  norm_num at this
