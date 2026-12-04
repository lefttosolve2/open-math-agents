import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by nlinarith [Real.pi_pos, mul_comm Real.pi x]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
