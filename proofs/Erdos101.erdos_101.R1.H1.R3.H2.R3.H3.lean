import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R3.H3

Apply `focal_ray_cap_three`, `focal_pencil_size_bound`, and `focal_pencil_upper_bound` from
`OMA.R_Erdos101_erdos_101_R1_H1_R3` at the fourth focal hub `q4`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R3H3

open EuclideanGeometry
open scoped Classical

theorem h3 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H3 := by
  intro S W4 hW4S q4 hq4S hq4W4 hfour
  exact ⟨fun _ hL => OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_ray_cap_three hW4S hq4S hq4W4 hfour hL,
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_pencil_size_bound hW4S hq4S hq4W4 hfour,
    OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_pencil_upper_bound hq4S hfour⟩

end ProofR1H1R3H2R3H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H3 :=
  ProofR1H1R3H2R3H3.h3
