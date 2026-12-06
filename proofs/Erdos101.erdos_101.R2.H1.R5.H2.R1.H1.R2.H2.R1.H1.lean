import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2_H2_R1
import Mathlib
/-! Maximal packing and deletion for @bennybuoy. -/
open Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2_H2_R1.H1 := by
  classical
  intro V I _ _ U edges bad non size cap
  let Q := (Finset.univ : Finset I).powerset.filter fun (P : Finset I) =>
    (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧ (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j))
  have nonQ : Q.Nonempty := ⟨∅,by simp [Q]⟩
  obtain ⟨P,hP,maximal⟩ := Q.exists_max_image Finset.card nonQ
  obtain ⟨inc,pw⟩ := (mem_filter.mp hP).2
  let D := P.biUnion edges
  have bound : D.card ≤ 3*P.card := by
    simpa [mul_comm] using card_biUnion_le_card_mul P edges 3 (fun i _ => size i)
  have small := cap P inc pw
  have sub : D ⊆ U := biUnion_subset.mpr (fun i hi => (inc i hi).1)
  have eq := card_sdiff_add_card_eq_card sub
  refine ⟨SDiff.sdiff U D,sdiff_subset,by omega,?_⟩
  intro i he hb
  have sep {j} (hj : j ∈ P) : Disjoint (edges i) (edges j) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp (he hp)).2 (mem_biUnion.mpr ⟨j,hj,hp'⟩)
  have ni : i ∉ P := fun hi => (non i).ne_empty (disjoint_self.mp (sep hi))
  have enlarged : insert i P ∈ Q := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨he.trans sdiff_subset,hb⟩
      · exact inc _ hj
    · intro j hj k hk ne
      rcases mem_insert.mp hj with hji|hjp <;> rcases mem_insert.mp hk with hki|hkp
      · exact (ne (hji.trans hki.symm)).elim
      · exact hji.symm ▸ sep hkp
      · exact hki.symm ▸ (sep hjp).symm
      · exact pw hjp hkp ne
  have := maximal _ enlarged
  rw [card_insert_of_notMem ni] at this
  omega
