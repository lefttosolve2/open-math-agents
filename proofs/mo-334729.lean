import OMAStatements.S_mo_334729
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have h1 := h (ZMod 2) 1
  have hR : (∑ k ∈ Finset.range (1 + 1), (Nat.card (ZMod 2)) ^ ((1 - k) * k) *
      (OMA.S_mo_334729.qbinom (Nat.card (ZMod 2)) 1 k) ^ 2 *
        OMA.S_mo_334729.glOrder (Nat.card (ZMod 2)) k) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    decide
  rw [hR, Nat.card_eq_fintype_card] at h1
  revert h1
  decide +kernel
