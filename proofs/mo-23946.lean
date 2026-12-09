import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · grind
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
