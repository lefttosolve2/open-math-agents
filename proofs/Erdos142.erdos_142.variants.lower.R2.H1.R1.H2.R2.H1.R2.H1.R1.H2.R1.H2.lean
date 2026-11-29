import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1.H2 := by
  classical
  intro F hF
  let S : Finset (Finset (Finset ℕ)) :=
    F.powerset.filter (fun P => (P : Set (Finset ℕ)).PairwiseDisjoint id)
  have hS_ne : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset F), ?_⟩⟩
    simp
  obtain ⟨P, hPS, hPmax⟩ := S.exists_max_image Finset.card hS_ne
  have hPF : P ⊆ F := mem_powerset.mp (mem_filter.mp hPS).1
  have hPdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id := (mem_filter.mp hPS).2
  refine ⟨P, hPF, hPdisj, ?_, ?_⟩
  · calc
      (P.biUnion id).card ≤ ∑ e ∈ P, (id e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ P, 3 := sum_le_sum fun e he => (hF e (hPF he)).2
      _ = 3 * P.card := by simp [mul_comm]
  · intro e heF
    by_cases heP : e ∈ P
    · obtain ⟨x, hxe⟩ := (hF e heF).1
      exact ⟨x, hxe, mem_biUnion.mpr ⟨e, heP, hxe⟩⟩
    · by_contra hno
      push_neg at hno
      have hdisj_e : ∀ f ∈ P, Disjoint e f := by
        intro f hfP
        rw [Finset.disjoint_left]
        intro x hxe hxf
        exact hno x hxe (mem_biUnion.mpr ⟨f, hfP, hxf⟩)
      have hIns : insert e P ∈ S := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heF hPF), ?_⟩
        intro a ha b hb hab
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hdisj_e b hb
        · exact (hdisj_e a ha).symm
        · exact hPdisj ha hb hab
      have hle := hPmax (insert e P) hIns
      rw [card_insert_of_notMem heP] at hle
      omega
