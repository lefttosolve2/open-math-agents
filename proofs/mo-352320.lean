import OMAStatements.S_mo_352320
import Mathlib

-- For s = 0 the two generators coincide. For s nonzero the ideal contains the unit
-- C s = (X + C s) - X.

open Polynomial OMA.S_mo_352320 in
theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · unfold fiber
    simp
  · intro s hs
    unfold fiber
    have h1 : (X : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) :=
      Ideal.subset_span (by simp)
    have h2 : (X + C s : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) :=
      Ideal.subset_span (by simp)
    have h3 : (C s : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) := by
      have := Ideal.sub_mem _ h2 h1
      simpa using this
    exact Ideal.eq_top_of_isUnit_mem _ h3 (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs))
