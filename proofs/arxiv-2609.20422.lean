import OMAStatements.S_arxiv_2609_20422
import Mathlib
open Finset

namespace OMA.S_arxiv_2609_20422

private lemma main_proof : ∀ k : ℕ, 2 ≤ k → ∀ M : Finset ℕ, M ⊆ Icc 1 k → 1 ≤ M.card →
    M.card ≤ k - 1 →
    M.card ≤ ((M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩ Icc 1 (k - 1)).card := by
  intro k hk M hMsub hM1 hMk
  set P := (M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩ Icc 1 (k - 1)
  by_cases hkM : k ∈ M
  · let C := Icc 1 (k - 1) \ M
    have hCne : C.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      have hcard := card_le_card h
      rw [Nat.card_Icc] at hcard
      have hmem : k ∉ Icc 1 (k - 1) := by simp; omega
      have hssub : Icc 1 (k - 1) ⊂ M := by
        rw [ssubset_iff_of_subset h]
        exact ⟨k, hkM, hmem⟩
      have hlt := card_lt_card hssub
      rw [Nat.card_Icc] at hlt
      omega
    let j := C.max' hCne
    have hjC : j ∈ C := max'_mem C hCne
    have hj_icc : j ∈ Icc 1 (k - 1) := (mem_sdiff.mp hjC).1
    have hj_notM : j ∉ M := (mem_sdiff.mp hjC).2
    have hj_bounds : 1 ≤ j ∧ j ≤ k - 1 := mem_Icc.mp hj_icc
    have hj1_M : j + 1 ∈ M := by
      by_cases hj_top : j + 1 = k
      · rw [hj_top]; exact hkM
      · by_contra hnot
        have hj1_C : j + 1 ∈ C := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩
        have hle := le_max' C (j + 1) hj1_C
        omega
    have hj_P : j ∈ P := by
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨j + 1, hj1_M, ?_⟩, hj_icc⟩
      simp
    have hsub : insert j (M.erase k) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hj_P
      · obtain ⟨hxne, hxM⟩ := mem_erase.mp hx'
        have hx_icc := mem_Icc.mp (hMsub hxM)
        refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hxM, by simp⟩,
          mem_Icc.mpr ⟨hx_icc.1, by omega⟩⟩
    have hj_not_er : j ∉ M.erase k := fun h => hj_notM (mem_of_mem_erase h)
    have hcard_ins : (insert j (M.erase k)).card = M.card := by
      rw [card_insert_of_notMem hj_not_er, card_erase_of_mem hkM]
      omega
    rw [← hcard_ins]
    exact card_le_card hsub
  · have hsub : M ⊆ P := by
      intro x hx
      have hx_icc := mem_Icc.mp (hMsub hx)
      have hxne : x ≠ k := fun h => hkM (h ▸ hx)
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, by simp⟩,
        mem_Icc.mpr ⟨hx_icc.1, by omega⟩⟩
    exact card_le_card hsub

end OMA.S_arxiv_2609_20422

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := OMA.S_arxiv_2609_20422.main_proof

