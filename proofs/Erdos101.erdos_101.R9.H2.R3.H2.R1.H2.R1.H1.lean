import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro α β _ S L F r t pos uniform avoid
  let P := L.powerset.filter fun (M : Finset β) => (M : Set β).PairwiseDisjoint F
  have init : (∅ : Finset β) ∈ P := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨M,hM,maximal⟩ := P.exists_max_image Finset.card ⟨_,init⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hM
  have subL := mem_powerset.mp sub
  refine ⟨M,subL,dis,?_⟩
  let E := M.biUnion F
  have es : E ⊆ S := by
    intro p hp
    obtain ⟨l,hl,hp⟩ := mem_biUnion.mp hp
    exact (uniform l (subL hl)).1 hp
  by_contra! small
  have size : E.card = r*M.card := by
    rw [Finset.card_biUnion dis, sum_congr rfl (fun l hl => (uniform l (subL hl)).2)]
    simp [Nat.mul_comm]
  obtain ⟨l,hl,miss⟩ := avoid E es (by simpa [size] using small)
  have fresh : l ∉ M := by
    intro hm
    have incl : F l ⊆ E := subset_biUnion_of_mem F hm
    have z := (disjoint_self.mp (miss.mono_left incl))
    have := (uniform l hl).2
    simp [z] at this
    omega
  have larger : insert l M ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hl subL), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨dis, fun i hi _ => miss.symm.mono_right (subset_biUnion_of_mem F hi)⟩
  have := maximal _ larger
  rw [card_insert_of_notMem fresh] at this
  omega
