import OMAStatements.S_mo_325896
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ _ p _ _ relation J
  have hr : relation = X - C (-(X ^ p)) := by
    show C (X ^ p) + X = X - C (-(X ^ p))
    rw [map_neg, sub_neg_eq_add, add_comm]
  have hJ : J = Ideal.span ({X - C (-(X ^ p))} : Set (Polynomial (Polynomial k))) := by
    show Ideal.span {relation} = _
    rw [hr]
  refine ⟨(Ideal.quotientEquivAlgOfEq k hJ).trans
    ((quotientSpanXSubCAlgEquiv (-(X ^ p) : Polynomial k)).restrictScalars k), ?_, ?_⟩
  · simp
  · simp
