import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2

namespace Erdos101R2H3

theorem h_nonneg : ∀ a : ℕ, 0 ≤ a := by
  intro a
  omega

end Erdos101R2H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H3 :=
  Erdos101R2H3.h_nonneg
