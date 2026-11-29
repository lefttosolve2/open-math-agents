import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMAProof59818H1
open EuclideanGeometry MvPolynomial

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro S F hF T' hT t ht
  obtain ⟨h1, h2, h3⟩ := hT t ht
  exact ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]),
    hF _ t.1.2, hF _ t.2.1.2, hF _ t.2.2.2⟩

end OMAProof59818H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := OMAProof59818H1.main
