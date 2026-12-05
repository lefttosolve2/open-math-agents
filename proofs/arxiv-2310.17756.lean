import OMAStatements.S_arxiv_2310_17756
import Mathlib

lemma OMA.oi_eq {A : Type*} (n : ℕ) (S : Finset A) (h : S.card = n) :
    OMA.S_arxiv_2310_17756.orderedInsertions n S = n.factorial := by
  classical
  unfold OMA.S_arxiv_2310_17756.orderedInsertions
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (S.equivFinOfCardEq h).symm, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hdisj hg hd
  unfold OMA.S_arxiv_2310_17756.insertionCoeff
  have key : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      OMA.S_arxiv_2310_17756.orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
      OMA.S_arxiv_2310_17756.orderedInsertions (r - j) ((gamma \ beta) ∪ B) =
      (r + s - j).factorial * (r - j).factorial := by
    intro beta hb B hB
    rw [Finset.mem_powersetCard] at hb hB
    have h1 : (gamma \ beta).card = i - j := by
      rw [Finset.card_sdiff_of_subset hb.1, hg, hb.2]
    have h2 : (delta \ B).card = r - i + s := by
      rw [Finset.card_sdiff_of_subset hB.1, hd, hB.2]
      omega
    have d1 : Disjoint (gamma \ beta) (delta \ B) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have d2 : Disjoint (gamma \ beta) B := hdisj.mono Finset.sdiff_subset hB.1
    have c1 : ((gamma \ beta) ∪ (delta \ B)).card = r + s - j := by
      rw [Finset.card_union_of_disjoint d1, h1, h2]
      omega
    have c2 : ((gamma \ beta) ∪ B).card = r - j := by
      rw [Finset.card_union_of_disjoint d2, h1, hB.2]
      omega
    rw [OMA.oi_eq _ _ c1, OMA.oi_eq _ _ c2]
  rw [Finset.sum_congr rfl (fun beta hb => Finset.sum_congr rfl (fun B hB => key beta hb B hB))]
  simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, hg, hd]
  ring
