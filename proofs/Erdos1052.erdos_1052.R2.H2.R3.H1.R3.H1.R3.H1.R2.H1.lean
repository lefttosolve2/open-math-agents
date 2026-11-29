import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H1.R2.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2.H1 := by
  intro n S hn hpos
  have hsub : S.filter (fun p => p ∣ n) ⊆ Finset.Icc 1 n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hone : 1 ≤ p := by
      have := hpos p hp'.1
      omega
    exact Finset.mem_Icc.mpr ⟨hone, Nat.le_of_dvd hn hp'.2⟩
  have hcard : (Finset.Icc 1 n).card = n := by
    have hone : 1 ≤ n := by omega
    simp [Finset.card_Icc, hone]
    omega
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

