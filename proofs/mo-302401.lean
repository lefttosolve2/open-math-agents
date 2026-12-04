import OMAStatements.S_mo_302401
import Mathlib

open OMA.S_mo_302401 in
-- When c <= y the bet value is 1 - (1 + s) c.
theorem OMA.bet_eval (s c y : ℝ) (h : c ≤ y) : betValue s c y = 1 - (1 + s) * c := by
  unfold betValue
  rw [max_eq_left (by linarith), min_eq_left h]
  ring

open OMA.S_mo_302401 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  constructor
  · constructor
    · intro h s hs
      have h1 := h s hs
      rw [OMA.bet_eval _ _ _ (hxs s hs).2] at h1
      unfold checkValue at h1
      have hpos : (1 + s) ≠ 0 := by linarith
      rw [eq_div_iff hpos]
      linarith
    · intro h s hs
      rw [OMA.bet_eval _ _ _ (hxs s hs).2, h s hs]
      unfold checkValue
      have hpos : (1 + s) ≠ 0 := by linarith
      field_simp
  · intro h y hy s hs
    have hle : x s ≤ y := (hxs s hs).2.trans hy.1
    rw [OMA.bet_eval _ _ _ hle, h s hs]
    unfold checkValue
    have hpos : (1 + s) ≠ 0 := by linarith
    field_simp
    ring
