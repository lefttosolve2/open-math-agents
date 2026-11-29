import OMAStatements.S_mo_345359
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hh := h (ZMod 2) (by simp [ZMod.ringChar_zmod_n] : ringChar (ZMod 2) ≠ 0) 2 (by omega)
  have bad : ¬ ∃ a : Fin 2 → ZMod 2, (∀ i, a i ≠ 0) ∧ (∑ i, a i) = ∏ i, a i := by
    decide
  exact bad hh
