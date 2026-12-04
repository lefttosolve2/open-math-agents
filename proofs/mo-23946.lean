import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : Real.pi * (n : ℝ) = Real.pi * x := by rw [← hn]; ring
    exact mul_left_cancel₀ Real.pi_ne_zero h
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
