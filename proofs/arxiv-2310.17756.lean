import OMAStatements.S_arxiv_2310_17756
import Mathlib

namespace OMA.X231017756
open OMA.S_arxiv_2310_17756

theorem oi {A : Type*} (n : ℕ) (S : Finset A) :
    orderedInsertions n S = if S.card = n then n.factorial else 0 := by
  classical
  unfold orderedInsertions
  split_ifs with h
  · have e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [h])).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun e => h ?_⟩
    have := Fintype.card_congr e
    simpa using this.symm

end OMA.X231017756

open OMA.S_arxiv_2310_17756 OMA.X231017756 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hd hg hdl
  unfold insertionCoeff
  have key : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
        orderedInsertions (r - j) ((gamma \ beta) ∪ B) =
      (r - j).factorial * (r + s - j).factorial := by
    intro beta hb B hB
    rw [Finset.mem_powersetCard] at hb hB
    have d1 : Disjoint (gamma \ beta) (delta \ B) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd
    have d2 : Disjoint (gamma \ beta) B :=
      Disjoint.mono Finset.sdiff_subset hB.1 hd
    have c1 : (gamma \ beta).card = i - j := by
      rw [Finset.card_sdiff_of_subset hb.1, hg, hb.2]
    have c2 : (delta \ B).card = 2 * (r - i) + s - (r - i) := by
      rw [Finset.card_sdiff_of_subset hB.1, hdl, hB.2]
    rw [oi, oi, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2, c1, c2, hB.2,
      if_pos (by omega), if_pos (by omega), mul_comm]
  rw [Finset.sum_congr rfl (fun beta hb => Finset.sum_congr rfl (key beta hb)),
    Finset.sum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_powersetCard,
    hg, hdl, smul_eq_mul, smul_eq_mul]
  ring
