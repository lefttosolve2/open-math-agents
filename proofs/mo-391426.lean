import OMAStatements.S_mo_391426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, ?_, ?_⟩
  · intro S
    unfold OMA.S_mo_391426.enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, h1, h2⟩
      exact ⟨hsub, hcard, Finset.card_image_iff.1 (h1.trans hcard.symm),
        Finset.card_image_iff.1 (h2.trans hcard.symm)⟩
    · rintro ⟨hsub, hcard, h1, h2⟩
      exact ⟨⟨hsub, hcard⟩, (Finset.card_image_iff.2 h1).trans hcard,
        (Finset.card_image_iff.2 h2).trans hcard⟩
  · exact Finset.card_powersetCard k E
  · rw [Finset.card_powersetCard]
    have h1 : E.card ≤ n * n := by
      have h := Finset.card_le_univ E
      simpa [Fintype.card_prod, Fintype.card_fin] using h
    calc E.card.choose k ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n * n) ^ k := Nat.pow_le_pow_left h1 k
      _ = n ^ (2 * k) := by rw [← sq, ← pow_mul]
