import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1
  intro p q r hp hp2 hr hd
  haveI := Fact.mk hp
  obtain ⟨s, rfl⟩ := hr
  have hz : ((1 + q ^ (s + s) : ℕ) : ZMod p) = 0 := by
    first
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    | exact (ZMod.natCast_eq_zero_iff_dvd _ p).mpr hd
    | exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(q : ZMod p) ^ s, by linear_combination (-1 : ZMod p) * hz⟩
  have h3 := (ZMod.exists_sq_eq_neg_one_iff).mp hsq
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

end ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2_H1.leaf
