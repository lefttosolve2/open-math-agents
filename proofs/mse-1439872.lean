import OMAStatements.S_mse_1439872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1439872.main := by
  intro x h
  by_contra hx
  rw [Int.not_even_iff_odd] at hx
  obtain ⟨k, rfl⟩ := hx
  apply h
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by linear_combination 4 * ht⟩
