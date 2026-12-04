import OMAStatements.S_mo_286160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨h1, h2⟩ := abs_lt.mp hh
  have c1 : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
  have c2 : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
  constructor
  · rcases le_or_gt 0 h with h0 | h0
    · have e1 : min 1 (1 + h) = 1 := min_eq_left (by linarith)
      have e2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
      simp only [OMA.S_mo_286160.clip, OMA.S_mo_286160.clipSlope]
      rw [c1, e1, e2, if_neg (not_lt.mpr (by linarith)), if_neg (not_lt.mpr (by linarith))]
      ring
    · have e1 : min 1 (1 + h) = 1 + h := min_eq_right (by linarith)
      have e2 : max (-1 : ℝ) (1 + h) = 1 + h := max_eq_right (by linarith)
      simp only [OMA.S_mo_286160.clip, OMA.S_mo_286160.clipSlope]
      rw [c1, e1, e2, if_neg (not_lt.mpr (by linarith)), if_pos (by linarith)]
      ring
  · rcases le_or_gt 0 h with h0 | h0
    · have e1 : min 1 (-1 + h) = -1 + h := min_eq_right (by linarith)
      have e2 : max (-1 : ℝ) (-1 + h) = -1 + h := max_eq_right (by linarith)
      simp only [OMA.S_mo_286160.clip, OMA.S_mo_286160.clipSlope]
      rw [c2, e1, e2, if_neg (not_lt.mpr (by linarith)), if_pos (by linarith)]
      ring
    · have e1 : min 1 (-1 + h) = -1 + h := min_eq_right (by linarith)
      have e2 : max (-1 : ℝ) (-1 + h) = -1 := max_eq_left (by linarith)
      simp only [OMA.S_mo_286160.clip, OMA.S_mo_286160.clipSlope]
      rw [c2, e1, e2, if_pos (by linarith)]
      ring
