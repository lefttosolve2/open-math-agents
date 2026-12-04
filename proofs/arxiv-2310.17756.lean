import OMAStatements.S_arxiv_2310_17756

open scoped BigOperators Nat
open OMA.S_arxiv_2310_17756

private lemma orderedInsertions_eq_factorial {A : Type*} {n : ℕ} {S : Finset A}
    (hcard : S.card = n) : orderedInsertions n S = n ! := by
  classical
  dsimp only [orderedInsertions]
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcard])),
    Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hdisj hgamma hdelta
  dsimp only [insertionCoeff]
  have hterm : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
        orderedInsertions (r - j) ((gamma \ beta) ∪ B) =
      (r + s - j)! * (r - j)! := by
    intro beta hbeta B hB
    rw [Finset.mem_powersetCard] at hbeta hB
    have hd1 : Disjoint (gamma \ beta) (delta \ B) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hd2 : Disjoint (gamma \ beta) B :=
      hdisj.mono Finset.sdiff_subset hB.1
    have hsb1 := Finset.card_sdiff_add_card_eq_card hbeta.1
    have hsb2 := Finset.card_sdiff_add_card_eq_card hB.1
    have hc1 : ((gamma \ beta) ∪ (delta \ B)).card = r + s - j := by
      rw [Finset.card_union_of_disjoint hd1]
      omega
    have hc2 : ((gamma \ beta) ∪ B).card = r - j := by
      rw [Finset.card_union_of_disjoint hd2]
      omega
    rw [orderedInsertions_eq_factorial hc1, orderedInsertions_eq_factorial hc2]
  have hsum :
      (∑ beta ∈ gamma.powersetCard j, ∑ B ∈ delta.powersetCard (r - i),
        orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
          orderedInsertions (r - j) ((gamma \ beta) ∪ B)) =
      ∑ _beta ∈ gamma.powersetCard j, ∑ _B ∈ delta.powersetCard (r - i),
        ((r + s - j)! * (r - j)!) :=
    Finset.sum_congr rfl fun beta hbeta =>
      Finset.sum_congr rfl fun B hB => hterm beta hbeta B hB
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_powersetCard, hgamma, hdelta, smul_eq_mul]
  ring
