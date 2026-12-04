import OMAStatements.S_arxiv_2112_04238
import Mathlib

/-!
Write m = k + 1. The right side is a sum over (k+1)-sets s of (k+1) copies of the monomial of s,
i.e. a sum over pairs (s, i) with i ∈ s. Swapping the order of summation, for fixed i the sets s
containing i correspond bijectively (t ↦ insert i t, s ↦ s.erase i) to the k-subsets t of
univ.erase i, and X i times the monomial of t is the monomial of insert i t.
-/

open Finset MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04238.main := by
  intro n m _ hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [OMA.S_arxiv_2112_04238.elementary, Nat.add_sub_cancel, Finset.mul_sum]
  have hR : ∀ s ∈ (univ : Finset (Fin n)).powersetCard (k + 1),
      ((k + 1 : ℕ) : MvPolynomial (Fin n) ℚ) * ∏ j ∈ s, X j = ∑ _i ∈ s, ∏ j ∈ s, X j := by
    intro s hs
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hR]
  have hC : ∑ s ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ∑ _i ∈ s,
        ∏ j ∈ s, (X j : MvPolynomial (Fin n) ℚ) =
      ∑ i : Fin n, ∑ s ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun s => i ∈ s),
        ∏ j ∈ s, (X j : MvPolynomial (Fin n) ℚ) :=
    Finset.sum_comm' (by intro s i; simp)
  rw [hC]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnot : ∀ t ∈ (univ.erase i).powersetCard k, i ∉ t := by
    intro t ht h
    have := (Finset.mem_powersetCard.mp ht).1 h
    simp at this
  refine Finset.sum_nbij' (fun t => insert i t) (fun s => s.erase i) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hit := hnot t ht
    rw [Finset.mem_powersetCard] at ht
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_insert_of_notMem hit, ht.2]
    exact ⟨⟨Finset.subset_univ _, rfl⟩, Finset.mem_insert_self i t⟩
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hs.2, hs.1.2]
    exact ⟨Finset.erase_subset_erase i (Finset.subset_univ s), Nat.add_sub_cancel k 1⟩
  · intro t ht
    exact Finset.erase_insert (hnot t ht)
  · intro s hs
    exact Finset.insert_erase (Finset.mem_filter.mp hs).2
  · intro t ht
    exact (Finset.prod_insert (hnot t ht)).symm
