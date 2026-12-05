import OMAStatements.S_arxiv_2310_17756
import Mathlib

/-!
`orderedInsertions n S` counts bijections `Fin n ≃ S`, which is `n!` when `#S = n`.
For `β ⊆ γ` of size `j` and `B ⊆ δ` of size `r - i`, the two unions are disjoint unions of
sizes `r + s - j` and `r - j`, so every term of the double sum equals `(r + s - j)! * (r - j)!`,
and the number of terms is `i.choose j * (2 (r - i) + s).choose (r - i)`.
-/

open Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir γ δ hdis hγ hδ
  have hOI : ∀ (n : ℕ) (S : Finset A), S.card = n →
      OMA.S_arxiv_2310_17756.orderedInsertions n S = n ! := by
    intro n S hS
    unfold OMA.S_arxiv_2310_17756.orderedInsertions
    have e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
  unfold OMA.S_arxiv_2310_17756.insertionCoeff
  rw [Finset.sum_congr rfl
    (g := fun _ => (2 * (r - i) + s).choose (r - i) * ((r + s - j)! * (r - j)!)) ?_]
  · rw [Finset.sum_const, Finset.card_powersetCard, hγ, smul_eq_mul]
    ring
  intro β hβ
  rw [Finset.mem_powersetCard] at hβ
  rw [Finset.sum_congr rfl (g := fun _ => (r + s - j)! * (r - j)!) ?_]
  · rw [Finset.sum_const, Finset.card_powersetCard, hδ, smul_eq_mul]
  intro B hB
  rw [Finset.mem_powersetCard] at hB
  have h1 : (γ \ β).card = i - j := by rw [Finset.card_sdiff_of_subset hβ.1, hγ, hβ.2]
  have h2 : (δ \ B).card = 2 * (r - i) + s - (r - i) := by
    rw [Finset.card_sdiff_of_subset hB.1, hδ, hB.2]
  have d1 : Disjoint (γ \ β) (δ \ B) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hdis)
  have d2 : Disjoint (γ \ β) B :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right hB.1 hdis)
  rw [hOI (r + s - j) _ (by rw [Finset.card_union_of_disjoint d1, h1, h2]; omega),
    hOI (r - j) _ (by rw [Finset.card_union_of_disjoint d2, h1, hB.2]; omega)]
