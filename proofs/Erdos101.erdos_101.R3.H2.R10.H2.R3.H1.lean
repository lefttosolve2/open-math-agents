import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

/-! Bound the number of chosen supports containing a fixed anchor by counting its secants. -/

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H1 := by
  classical
  intro B U cap gen
  choose! a ha b hb c hc d hd rest using gen
  let S := fun p : ℝ² => ({a p, b p, c p, d p} : Finset ℝ²)
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_, a p, by simp [S], b p, by simp [S], c p, by simp [S],
      d p, by simp [S], rest p hp⟩
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha p hp, hb p hp, hc p hp, hd p hp]
    · have h₁ := Finset.card_insert_le (a p) ({b p, c p, d p} : Finset ℝ²)
      have h₂ := Finset.card_insert_le (b p) ({c p, d p} : Finset ℝ²)
      have h₃ := Finset.card_insert_le (c p) ({d p} : Finset ℝ²)
      rw [Finset.card_singleton] at h₃
      dsimp [S]
      omega
  · intro x
    let V := fun y : ℝ² => U.filter (fun p => p ∈ line[ℝ, x, y])
    have cover : U.filter (fun p => x ∈ S p) ⊆ (B.erase x).biUnion V := by
      intro p hmem
      obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hab, hcd, _, h₁, h₂⟩ := rest p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      apply Finset.mem_biUnion.mpr
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, Finset.mem_erase.mpr ⟨hab.symm, hb p hp⟩, Finset.mem_filter.mpr ⟨hp, h₁⟩⟩
      · exact ⟨_, Finset.mem_erase.mpr ⟨hab, ha p hp⟩, Finset.mem_filter.mpr ⟨hp, by rwa [Set.pair_comm]⟩⟩
      · exact ⟨_, Finset.mem_erase.mpr ⟨hcd.symm, hd p hp⟩, Finset.mem_filter.mpr ⟨hp, h₂⟩⟩
      · exact ⟨_, Finset.mem_erase.mpr ⟨hcd, hc p hp⟩, Finset.mem_filter.mpr ⟨hp, by rwa [Set.pair_comm]⟩⟩
    by_cases hx : x ∈ B
    · apply (Finset.card_le_card cover).trans
      apply Finset.card_biUnion_le.trans
      calc
        ∑ y ∈ B.erase x, (V y).card ≤ ∑ _y ∈ B.erase x, 2 := Finset.sum_le_sum
          fun y hy => cap x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm
        _ ≤ 2 * B.card := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_card (Finset.erase_subset x B))
    · have empty : U.filter (fun p => x ∈ S p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨hp, h⟩ := Finset.mem_filter.mp h
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl
        exacts [hx (ha p hp), hx (hb p hp), hx (hc p hp), hx (hd p hp)]
      simp [empty]
