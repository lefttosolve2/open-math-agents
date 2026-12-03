import OMAStatements.S_mo_286160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  rw [abs_lt] at hh
  unfold OMA.S_mo_286160.clip OMA.S_mo_286160.clipSlope
  constructor
  · rcases lt_or_ge h 0 with h0 | h0
    · rw [if_neg (by linarith), if_pos (by linarith)]
      rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by norm_num), max_eq_right (by norm_num)]
      ring
    · rw [if_neg (by linarith), if_neg (by linarith)]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_left (by norm_num), max_eq_right (by norm_num)]
      ring
  · rcases lt_or_ge h 0 with h0 | h0
    · rw [if_pos (by linarith)]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num), max_eq_left (by norm_num)]
      ring
    · rw [if_neg (by linarith), if_pos (by linarith)]
      rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by norm_num), max_eq_left (by norm_num)]
      ring
