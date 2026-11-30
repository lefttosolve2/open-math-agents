import OMAStatements.S_mo_447455
import Mathlib

open OMA.S_mo_447455

theorem OMA.P447455.alpha_eq (m : ℚ) (h : m + 1 ≠ 0) : alpha m = m ^ 2 - m + 1 := by
  unfold alpha
  rw [div_eq_iff h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  rw [OMA.P447455.alpha_eq _ (by positivity), OMA.P447455.alpha_eq _ (by positivity),
    OMA.P447455.alpha_eq _ (by positivity)]
  refine ⟨by ring, ?_, ?_⟩
  · unfold beta
    ring
  · unfold gamma
    ring
