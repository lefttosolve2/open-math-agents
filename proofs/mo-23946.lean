import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    rw [mul_comm]
    exact hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩
