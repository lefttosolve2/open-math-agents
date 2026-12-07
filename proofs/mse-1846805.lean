import OMAStatements.S_mse_1846805
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1846805.main := by
  intro p _
  by_cases h2 : IsSquare (2 : ZMod p)
  · obtain ⟨r, hr⟩ := h2
    exact ⟨r, by rw [sq, ← hr]; ring⟩
  by_cases h3 : IsSquare (3 : ZMod p)
  · obtain ⟨r, hr⟩ := h3
    exact ⟨r, by rw [sq, ← hr]; ring⟩
  have h6 : IsSquare (6 : ZMod p) := by
    by_cases h60 : (6 : ZMod p) = 0
    · rw [h60]
      exact ⟨0, by ring⟩
    have hc2 : quadraticChar (ZMod p) 2 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h2
    have hc3 : quadraticChar (ZMod p) 3 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h3
    have hc6 : quadraticChar (ZMod p) 6 = 1 := by
      rw [show (6 : ZMod p) = 2 * 3 by norm_num, map_mul, hc2, hc3]
      norm_num
    exact (quadraticChar_one_iff_isSquare h60).mp hc6
  obtain ⟨r, hr⟩ := h6
  exact ⟨r, by rw [sq, ← hr]; ring⟩
