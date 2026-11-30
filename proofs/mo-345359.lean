import OMAStatements.S_mo_345359
import Mathlib

-- Problem mo-345359 (question 2): no. Over 𝔽_2 with n = 2 the only nonzero choice is
-- a_1 = a_2 = 1, and then a_1 + a_2 = 0 while a_1 a_2 = 1 (as noted in the comments).

open OMA.S_mo_345359

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hc : ringChar (ZMod 2) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  obtain ⟨a, ha, hs⟩ := h (ZMod 2) hc 2 le_rfl
  have key : ∀ b : Fin 2 → ZMod 2, (∀ i, b i ≠ 0) → ∑ i, b i ≠ ∏ i, b i := by
    decide
  exact key a ha hs
