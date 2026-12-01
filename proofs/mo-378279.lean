import OMAStatements.S_mo_378279
import Mathlib

open OMA.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨by simp [E], Nat.sqrt_pos.mpr hx, ?_⟩
  intro q
  unfold E
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro a ha
  split
  · apply Finset.sum_nonneg
    intro b hb
    split <;> positivity
  · exact le_rfl
