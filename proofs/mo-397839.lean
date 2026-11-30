import OMAStatements.S_mo_397839
import Mathlib

open OMA.S_mo_397839

namespace OMA.P_mo_397839

/-- A box on `Fin 3 × Bool`: the label of a product is the third label (or the common one), and
the second coordinate is taken from the left factor. -/
def op (x y : Fin 3 × Bool) : Fin 3 × Bool := (-(x.1 + y.1), x.2)

theorem isBox : IsBox (Prod.fst : Fin 3 × Bool → Fin 3) op where
  surjective := fun i => ⟨(i, false), rfl⟩
  of_ne := by decide
  of_eq := by decide

theorem not_comm : op (0, false) (0, true) ≠ op (0, true) (0, false) := by decide

end OMA.P_mo_397839

open OMA.P_mo_397839 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397839.main) := by
  intro h
  exact not_comm (h _ _ _ isBox _ _)
