import OMAStatements.S_mo_392549
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  obtain ⟨f, -⟩ := h (∅ : Scheme) (Scheme.emptyTo _) inferInstance inferInstance inferInstance
    inferInstance (fun K _ _ _ _ _ => fun x => isEmptyElim x)
  exact isEmptyElim (f (IsLocalRing.closedPoint ℚ))
