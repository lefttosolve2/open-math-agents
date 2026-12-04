import OMAStatements.S_mo_352320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [OMA.S_mo_352320.fiber]
  · intro s hs
    apply Ideal.eq_top_of_isUnit_mem _ _ (Polynomial.isUnit_C.mpr (Ne.isUnit hs))
    have h1 : Polynomial.X ∈ OMA.S_mo_352320.fiber s := Ideal.subset_span (by simp)
    have h2 : Polynomial.X + Polynomial.C s ∈ OMA.S_mo_352320.fiber s := Ideal.subset_span (by simp)
    have := Ideal.sub_mem _ h2 h1
    simpa using this
