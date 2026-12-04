import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1.H2 := by
  intro n F _ u v
  first
    | exact OMA.R_Erdos60_erdos_60_variants_two_copies_R1.ncard_eq_filter_card _ _ (fun _ => Iff.rfl)
    | (classical
       rw [Set.ncard_eq_toFinset_card']
       congr 1
       ext p
       simp)
