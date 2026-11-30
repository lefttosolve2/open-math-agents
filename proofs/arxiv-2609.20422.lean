import OMAStatements.S_arxiv_2609_20422
import Mathlib

open OMA.S_arxiv_2609_20422

namespace OMA.P_arxiv_2609_20422
end OMA.P_arxiv_2609_20422

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM _ hcard
  obtain ⟨j, hjI, hjM⟩ : ∃ j ∈ Finset.Icc 1 k, j ∉ M := by
    by_contra h
    push Not at h
    have : Finset.Icc 1 k ⊆ M := h
    have := Finset.card_le_card this
    simp at this
    omega
  rw [Finset.mem_Icc] at hjI
  refine Finset.card_le_card_of_injOn (fun i => if i < j then i else i - 1) ?_ ?_
  · intro i hi
    have hi : i ∈ M := hi
    have hiI := Finset.mem_Icc.1 (hM hi)
    have hij : i ≠ j := fun h => hjM (h ▸ hi)
    show (if i < j then i else i - 1) ∈ (↑((M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩
      Finset.Icc 1 (k - 1)) : Set ℕ)
    split_ifs with h
    all_goals simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    · exact ⟨⟨i, hi, Or.inr rfl⟩, by omega, by omega⟩
    · exact ⟨⟨i, hi, Or.inl rfl⟩, by omega, by omega⟩
  · intro a ha b hb hab
    have ha : a ∈ M := ha
    have hb : b ∈ M := hb
    have haI := Finset.mem_Icc.1 (hM ha)
    have hbI := Finset.mem_Icc.1 (hM hb)
    have haj : a ≠ j := fun h => hjM (h ▸ ha)
    have hbj : b ≠ j := fun h => hjM (h ▸ hb)
    simp only at hab
    split_ifs at hab <;> omega
