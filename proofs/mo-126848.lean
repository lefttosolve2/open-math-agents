import OMAStatements.S_mo_126848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126848.main := by
  change (∀ p : OMA.S_mo_126848.Params,
    OMA.S_mo_126848.step p (OMA.S_mo_126848.step p (OMA.S_mo_126848.step p p.2.2.2)) = OMA.S_mo_126848.step p p.2.2.2) ∧ _
  constructor <;> decide +kernel
