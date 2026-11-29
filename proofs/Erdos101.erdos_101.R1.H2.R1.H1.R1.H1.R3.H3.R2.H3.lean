import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := by
  intro S T hi p
  classical
  apply Finset.card_le_card_of_injOn (fun e => (e.2.1 : ℝ²))
  · intro e he
    exact e.2.1.property
  · intro e he f hf eq
    obtain ⟨heT, hep⟩ := Finset.mem_filter.mp he
    obtain ⟨hfT, hfp⟩ := Finset.mem_filter.mp hf
    apply hi heT hfT
    change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [hep,hfp,show (e.2.1 : ℝ²) = (f.2.1 : ℝ²) from eq]
