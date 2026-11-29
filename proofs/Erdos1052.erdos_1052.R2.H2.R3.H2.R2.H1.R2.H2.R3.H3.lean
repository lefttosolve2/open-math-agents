import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H3

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H3
  intro a p r ha hp hr hpr hd
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a + 1 := (Dvd.intro r rfl).trans hd
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a + 1 := (Dvd.intro_left p rfl).trans hd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases le_total p r with h | h
  · rw [min_eq_left h]
    have : p < r := lt_of_le_of_ne h hpr
    nlinarith
  · rw [min_eq_right h]
    have : r < p := lt_of_le_of_ne h (Ne.symm hpr)
    nlinarith

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H3 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H3.leaf
