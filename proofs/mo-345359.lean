import OMAStatements.S_mo_345359
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hc : ringChar (ZMod 2) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha, heq⟩ := h (ZMod 2) hc 2 (by omega)
  have htwo : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hall : ∀ i : Fin 2, a i = 1 := fun i => htwo (a i) (ha i)
  have hs : (∑ i : Fin 2, a i) = (0 : ZMod 2) := by
    calc
      (∑ i : Fin 2, a i) = (2 : ZMod 2) := by simp [hall]
      _ = 0 := ZMod.natCast_self 2
  have hp : (∏ i : Fin 2, a i) = (1 : ZMod 2) := by
    simp [hall]
  exact zero_ne_one (hs.symm.trans (heq.trans hp))
