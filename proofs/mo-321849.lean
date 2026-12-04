import OMAStatements.S_mo_321849
import Mathlib

open OMA.S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at this
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
