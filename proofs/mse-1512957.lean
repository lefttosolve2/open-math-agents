import OMAStatements.S_mse_1512957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1512957.main := by
  intro G _ a
  ext x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    exact (Commute.inv_left (show Commute a x from h)).eq
  · intro h
    have h2 := Commute.inv_left (show Commute a⁻¹ x from h)
    simpa using h2.eq
