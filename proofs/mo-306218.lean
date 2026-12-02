import OMAStatements.S_mo_306218
import Mathlib

/-!
Proof of mo-306218. Tychonoff's theorem: the product instance Pi.compactSpace.
-/

open OMA.S_mo_306218

theorem OMA.solution : type_of% @OMA.S_mo_306218.main := by
  intro ι X _ _
  infer_instance
