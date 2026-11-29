import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points line_through)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro V p hp
  let lines := (four_lines_finite V).toFinset.filter (fun L => p ∈ L)
  have rich (L : AffineSubspace ℝ ℝ²) (h : L ∈ lines) :
      L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp h).1
  have companion (L : AffineSubspace ℝ ℝ²) (h : L ∈ lines) :
      ∃ q ∈ V, q ∈ L ∧ p ≠ q := by
    let S := V.filter (fun q => q ∈ L)
    have hc : S.card = 4 := four_points (rich L h)
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp h).2⟩
    have he : 0 < (S.erase p).card := by rw [Finset.card_erase_of_mem hpS, hc]; decide
    obtain ⟨q, hq⟩ := Finset.card_pos.mp he
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
    exact ⟨q, (Finset.mem_filter.mp hqS).1, (Finset.mem_filter.mp hqS).2, hne.symm⟩
  choose q hV hL hne using companion
  apply Finset.card_le_card_of_injOn (fun L => if h : L ∈ lines then q L h else p)
  · intro L h
    change L ∈ lines at h
    simp only [dif_pos h]
    exact Finset.mem_filter.mpr ⟨hV L h, L, (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2, hL L h, hne L h⟩
  · intro L h M k eq
    change L ∈ lines at h
    change M ∈ lines at k
    simp only [dif_pos h, dif_pos k] at eq
    exact (line_through (rich L h) (Finset.mem_filter.mp h).2 (hL L h) (hne L h)).symm.trans
      (line_through (rich M k) (Finset.mem_filter.mp k).2 (by rw [eq]; exact hL M k) (hne L h))
