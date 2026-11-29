import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H2 := by
  intro S A hA L₁ h₁ L₂ h₂ hne
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [Finset.mem_inter, Finset.mem_filter] at ha hb
  have key : ∀ L ∈ A, a ∈ L → b ∈ L → L = line[ℝ, a, b] := by
    intro L hL haL hbL
    obtain ⟨p, _, q, _, _, hpq⟩ := (hA L hL).1
    rw [← hpq] at haL hbL ⊢
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab).symm
  exact hne ((key L₁ h₁ ha.1.2 hb.1.2).trans (key L₂ h₂ ha.2.2 hb.2.2).symm)
