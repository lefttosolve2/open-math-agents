import OMAStatements.S_arxiv_2310_17756

open OMA.S_arxiv_2310_17756
open scoped BigOperators Nat

private theorem orderedInsertions_of_card {A : Type*} {n : ℕ} {S : Finset A}
    (h : S.card = n) : orderedInsertions n S = n ! := by
  classical
  let e : Fin n ≃ ↥S := Fintype.equivOfCardEq (by simpa using h.symm)
  simpa [orderedInsertions, Nat.card_eq_fintype_card] using Fintype.card_equiv e

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A inst r s j i hji hir gamma delta hd hg hc
  unfold insertionCoeff
  calc
    _ = ∑ beta ∈ gamma.powersetCard j, ∑ B ∈ delta.powersetCard (r - i),
          (r + s - j)! * (r - j)! := by
      apply Finset.sum_congr rfl
      intro beta hbeta
      obtain ⟨hbg, hb⟩ := Finset.mem_powersetCard.mp hbeta
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hBd, hBc⟩ := Finset.mem_powersetCard.mp hB
      have h₁ : Disjoint (gamma \ beta) (delta \ B) :=
        hd.mono sdiff_le sdiff_le
      have h₂ : Disjoint (gamma \ beta) B := hd.mono sdiff_le hBd
      congr 1
      · apply orderedInsertions_of_card
        rw [Finset.card_union_of_disjoint h₁, Finset.card_sdiff_of_subset hbg,
          Finset.card_sdiff_of_subset hBd, hg, hb, hc, hBc]
        omega
      · apply orderedInsertions_of_card
        rw [Finset.card_union_of_disjoint h₂, Finset.card_sdiff_of_subset hbg, hg, hb, hBc]
        omega
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powersetCard, hg, hc, nsmul_eq_mul]
      ac_rfl
