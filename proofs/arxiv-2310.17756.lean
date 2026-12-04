import OMAStatements.S_arxiv_2310_17756

namespace OMA.Q231017756
open OMA.S_arxiv_2310_17756

lemma oi_eq {A : Type*} (n : ℕ) (S : Finset A) (h : S.card = n) :
    orderedInsertions n S = n.factorial := by
  classical
  unfold orderedInsertions
  have e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [h])).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]

end OMA.Q231017756

open OMA.S_arxiv_2310_17756 OMA.Q231017756 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hd hg hdl
  unfold insertionCoeff
  have key : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
        orderedInsertions (r - j) ((gamma \ beta) ∪ B) =
          (r - j).factorial * (r + s - j).factorial := by
    intro beta hb B hB
    rw [Finset.mem_powersetCard] at hb hB
    have c1 : (gamma \ beta).card = i - j := by
      rw [Finset.card_sdiff_of_subset hb.1, hg, hb.2]
    have c2 : (delta \ B).card = 2 * (r - i) + s - (r - i) := by
      rw [Finset.card_sdiff_of_subset hB.1, hdl, hB.2]
    have d1 : Disjoint (gamma \ beta) (delta \ B) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)
    have d2 : Disjoint (gamma \ beta) B :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hB.1 hd)
    rw [oi_eq _ _ (by rw [Finset.card_union_of_disjoint d1, c1, c2]; omega),
      oi_eq _ _ (by rw [Finset.card_union_of_disjoint d2, c1, hB.2]; omega)]
    ring
  rw [Finset.sum_congr rfl (fun beta hb => Finset.sum_congr rfl (fun B hB => key beta hb B hB))]
  simp only [Finset.sum_const, Finset.card_powersetCard, hg, hdl, smul_eq_mul]
  ring
