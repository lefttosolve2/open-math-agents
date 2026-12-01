import OMAStatements.S_mo_364814
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  induction p using (measure (fun q : Polynomial (Polynomial ℂ) => q.natDegree)).wf.induction with
  | h p ih =>
    by_cases hp : p.natDegree = 0
    · refine ⟨1, ?_⟩
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hp]
      simp
    · obtain ⟨n, hn⟩ := ih (C c * derivative p) (lt_of_le_of_lt (natDegree_C_mul_le c _) (natDegree_derivative_lt hp))
      exact ⟨n.succ, (Function.iterate_succ_apply _ n p).trans hn⟩