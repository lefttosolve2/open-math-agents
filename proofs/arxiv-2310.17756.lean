import OMAStatements.S_arxiv_2310_17756

open Finset OMA.S_arxiv_2310_17756
open scoped Nat

namespace OMA.X_arxiv_2310_17756

private theorem count_order {A : Type*} (n : ℕ) (S : Finset A) (hS : S.card = n) :
    orderedInsertions n S = Nat.factorial n := by
  classical
  have h : Fintype.card (Fin n) = Fintype.card (↥S) := by simp [hS]
  rw [orderedInsertions, Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h),
    Fintype.card_fin]

end OMA.X_arxiv_2310_17756

open OMA.X_arxiv_2310_17756

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hj hi gamma delta hgδ hg hδ
  unfold insertionCoeff
  calc
    _ = ∑ _β ∈ gamma.powersetCard j, ∑ _B ∈ delta.powersetCard (r-i), (r+s-j)!*(r-j)! := by
      apply sum_congr rfl
      intro β hβ
      apply sum_congr rfl
      intro B hB
      obtain ⟨hβs,hβc⟩ := mem_powersetCard.mp hβ
      obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
      have hCd : ((gamma \ β) ∪ (delta \ B)).card = r+s-j := by
        rw [card_union_of_disjoint (hgδ.mono sdiff_subset sdiff_subset),
          card_sdiff_of_subset hβs, card_sdiff_of_subset hBs, hg, hδ, hβc, hBc]
        omega
      have hCb : ((gamma \ β) ∪ B).card = r-j := by
        rw [card_union_of_disjoint (hgδ.mono sdiff_subset hBs), card_sdiff_of_subset hβs, hg,hβc,hBc]
        omega
      rw [count_order _ _ hCd, count_order _ _ hCb]
    _ = _ := by simp [card_powersetCard, nsmul_eq_mul,hg,hδ,mul_assoc,mul_left_comm,mul_comm]
