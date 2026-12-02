import OMAStatements.S_mo_279946
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279946.main := by
  exact fun _ _ => Matrix.det_vandermonde_ne_zero_iff
