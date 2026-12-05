import OMAStatements.S_mo_498032
import Mathlib

/-!
This is the Yoneda lemma, available in Mathlib as `CategoryTheory.yonedaEquiv`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_498032.main := by
  intro C _ X F
  exact ⟨CategoryTheory.yonedaEquiv⟩
