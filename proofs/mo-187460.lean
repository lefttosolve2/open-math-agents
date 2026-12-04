import OMAStatements.S_mo_187460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, ?_⟩
  intro h
  have hI : (∫ x in (0:ℝ)..L, (1:ℝ) ^ 2) = L := by simp
  rw [hI] at h
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos hL (sub_pos.mpr hc)]
