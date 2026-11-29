import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro E
  let P := E.filter Nat.Prime
  let product := fun S : Finset ℕ => ∏ p ∈ S, p
  refine ⟨P.powerset.image product, ?_, ?_, ?_⟩
  · calc
      _ ≤ P.powerset.card := card_image_le
      _ = 2 ^ P.card := card_powerset _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (card_filter_le _ _)
  · intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    have hs := mem_powerset.mp hS
    rw [show (product S).primeFactors = S from
      Nat.primeFactors_prod fun p hp => (mem_filter.mp (hs hp)).2]
    exact hs.trans (filter_subset _ _)
  · intro x t hx
    by_cases hz : x = 0
    · subst x
      refine ⟨product ∅, mem_image_of_mem _ (by simp), 0, by simp, Or.inl ?_⟩
      simp
    obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree x
    have sa := (Nat.primeFactors_mono (show a ∣ x by rw [← hab]; exact dvd_mul_left _ _) hz).trans hx
    have sb := (Nat.primeFactors_mono (show b ∣ x by rw [← hab, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hz).trans hx
    have supported : ∀ p ∈ a.primeFactors, p ≠ t → p ∈ P := by
      intro p hp hpt
      exact mem_filter.mpr ⟨(mem_insert.mp (sa hp)).resolve_left hpt, (Nat.mem_primeFactors.mp hp).1⟩
    have prodA : product a.primeFactors = a := Nat.prod_primeFactors_of_squarefree ha
    by_cases ht : t ∈ a.primeFactors
    · let S := a.primeFactors.erase t
      have hs : S ⊆ P := fun p hp => supported p (mem_erase.mp hp).2 (mem_erase.mp hp).1
      refine ⟨product S, mem_image_of_mem _ (mem_powerset.mpr hs), b, sb, Or.inr ?_⟩
      have he : t * product S = a := (mul_prod_erase a.primeFactors id ht).trans prodA
      rw [he, ← hab, mul_comm]
    · have hs : a.primeFactors ⊆ P := fun p hp => supported p hp (fun h => ht (h ▸ hp))
      refine ⟨product a.primeFactors, mem_image_of_mem _ (mem_powerset.mpr hs), b, sb, Or.inl ?_⟩
      rw [prodA, ← hab, mul_comm]
