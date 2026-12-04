import OMAStatements.S_mo_321849
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro h
    have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hn := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero (R := ℂ))
    simpa using hn
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
