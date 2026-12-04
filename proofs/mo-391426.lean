import OMAStatements.S_mo_391426
import Mathlib

open OMA.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨fun S => ?_, Finset.card_powersetCard _ _, ?_⟩
  · unfold enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSE, hc⟩, h1, h2⟩
      refine ⟨hSE, hc, ?_, ?_⟩
      · exact Finset.card_image_iff.mp (h1.trans hc.symm)
      · exact Finset.card_image_iff.mp (h2.trans hc.symm)
    · rintro ⟨hSE, hc, h1, h2⟩
      exact ⟨⟨hSE, hc⟩, (Finset.card_image_of_injOn h1).trans hc,
        (Finset.card_image_of_injOn h2).trans hc⟩
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n ^ 2 := by
      have := Finset.card_le_univ E
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using this
    calc E.card.choose k ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hE k
      _ = n ^ (2 * k) := by rw [← pow_mul]
