import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H2 := by
  intro S X Y Z T hi hm p
  constructor
  · apply Finset.card_le_card_of_injOn (fun e => (e.2.1 : ℝ²))
    · intro e he
      exact (hm e (Finset.mem_filter.mp he).1).2.1
    · intro e he f hf eq
      obtain ⟨heT, hep⟩ := Finset.mem_filter.mp he
      obtain ⟨hfT, hfp⟩ := Finset.mem_filter.mp hf
      apply hi heT hfT
      change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
      rw [hep,hfp,show (e.2.1 : ℝ²) = (f.2.1 : ℝ²) from eq]
  · apply Finset.card_le_card_of_injOn (fun e => (e.1 : ℝ²))
    · intro e he
      exact (hm e (Finset.mem_filter.mp he).1).1
    · intro e he f hf eq
      obtain ⟨heT, hep⟩ := Finset.mem_filter.mp he
      obtain ⟨hfT, hfp⟩ := Finset.mem_filter.mp hf
      apply hi heT hfT
      change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
      rw [hep,hfp,show (e.1 : ℝ²) = (f.1 : ℝ²) from eq]
