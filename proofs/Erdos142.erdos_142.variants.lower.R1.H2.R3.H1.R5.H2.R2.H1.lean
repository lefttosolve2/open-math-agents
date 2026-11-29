import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1
  intro k N r m hrm hmN
  classical
  set Am := ((Finset.Icc 1 N).powersetCard m).filter (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) with hAm
  set Ar := ((Finset.Icc 1 N).powersetCard r).filter (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) with hAr
  have hdc : Am.card * m.choose r ≤ Ar.card * (N - r).choose (m - r) := by
    apply Finset.card_mul_le_card_mul (fun (S T : Finset ℕ) => T ⊆ S)
    · intro S hS
      obtain ⟨hS1, hSf⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS1
      have hsub : S.powersetCard r ⊆ Finset.bipartiteAbove (fun (S T : Finset ℕ) => T ⊆ S) Ar S := by
        intro T hT
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
        rw [Finset.mem_bipartiteAbove]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTS.trans hSsub, hTc⟩, ?_⟩, hTS⟩
        intro t ht hap
        exact hSf t (ht.trans (Finset.coe_subset.mpr hTS)) hap
      calc m.choose r = (S.powersetCard r).card := by rw [Finset.card_powersetCard, hScard]
        _ ≤ _ := Finset.card_le_card hsub
    · intro T hT
      obtain ⟨hT1, -⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT1
      calc _ ≤ ((Finset.Icc 1 N \ T).powersetCard (m - r)).card := by
            apply Finset.card_le_card_of_injOn (fun S => S \ T)
            · intro S hS
              try simp only [Finset.mem_coe] at hS
              try simp only [Finset.mem_coe]
              have hS' : S ∈ Am ∧ T ⊆ S := Finset.mem_filter.mp hS
              obtain ⟨hS1, -⟩ := Finset.mem_filter.mp hS'.1
              obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS1
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.sdiff_subset_sdiff hSsub le_rfl, ?_⟩
              first
              | rw [Finset.card_sdiff hS'.2, hScard, hTcard]
              | rw [Finset.card_sdiff_of_subset hS'.2, hScard, hTcard]
            · intro S hS S' hS' h
              try simp only [Finset.mem_coe] at hS hS'
              have a : T ⊆ S := (Finset.mem_filter.mp hS).2
              have b : T ⊆ S' := (Finset.mem_filter.mp hS').2
              simp only at h
              rw [← Finset.sdiff_union_of_subset a, ← Finset.sdiff_union_of_subset b, h]
        _ = (N - r).choose (m - r) := by
            rw [Finset.card_powersetCard]
            congr 1
            first
            | rw [Finset.card_sdiff hTsub, hTcard]; simp
            | rw [Finset.card_sdiff_of_subset hTsub, hTcard]; simp
  have hc : N.choose m * m.choose r = N.choose r * (N - r).choose (m - r) := by
    first
    | exact Nat.choose_mul hrm
    | exact Nat.choose_mul hmN hrm
  have hpos : 0 < m.choose r := Nat.choose_pos hrm
  exact Nat.le_of_mul_le_mul_left (calc
    m.choose r * (N.choose r * Am.card) = N.choose r * (Am.card * m.choose r) := by ring
    _ ≤ N.choose r * (Ar.card * (N - r).choose (m - r)) := Nat.mul_le_mul_left _ hdc
    _ = Ar.card * (N.choose r * (N - r).choose (m - r)) := by ring
    _ = Ar.card * (N.choose m * m.choose r) := by rw [hc]
    _ = m.choose r * (N.choose m * Ar.card) := by ring) hpos

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H1.leaf
