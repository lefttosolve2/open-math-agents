import OMAStatements.S_mo_391426
import Mathlib

open OMA.S_mo_391426 in
theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨fun S => ?_, Finset.card_powersetCard _ _, ?_⟩
  · simp only [enumerate, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hk⟩, h1, h2⟩
      refine ⟨hS, hk, ?_, ?_⟩
      · exact Finset.card_image_iff.mp (h1.trans hk.symm)
      · exact Finset.card_image_iff.mp (h2.trans hk.symm)
    · rintro ⟨hS, hk, h1, h2⟩
      exact ⟨⟨hS, hk⟩, (Finset.card_image_of_injOn h1).trans hk, (Finset.card_image_of_injOn h2).trans hk⟩
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n * n := by
      have := Finset.card_le_univ E
      simpa using this
    calc E.card.choose k ≤ (n * n).choose k := Nat.choose_le_choose k hE
      _ ≤ (n * n) ^ k := Nat.choose_le_pow _ _
      _ = n ^ (2 * k) := by rw [← sq, ← pow_mul]
