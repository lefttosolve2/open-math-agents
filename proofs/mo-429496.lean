import OMAStatements.S_mo_429496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    simp at h0
    constructor
    · by_contra hneg
      have hneg' : x < 0 := not_le.mp hneg
      rw [abs_of_neg hneg', abs_of_neg (by linarith : x - 1 < 0)] at h0
      linarith
    · by_contra hneg
      have hneg' : 1 < x := not_le.mp hneg
      rw [abs_of_pos (by linarith : (0:ℝ) < x), abs_of_pos (by linarith : (0:ℝ) < x - 1)] at h0
      linarith
  · rintro ⟨h0, h1⟩ z
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    have h2 : |z - (z - 1)| ≤ |z| + |z - 1| := abs_sub _ _
    have h3 : z - (z - 1) = 1 := by ring
    rw [h3, abs_one] at h2
    linarith
