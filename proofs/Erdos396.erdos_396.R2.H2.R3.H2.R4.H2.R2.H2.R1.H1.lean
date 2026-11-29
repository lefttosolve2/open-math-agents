import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H2.R1
-- Credit: @josusanmartin
-- If p divides n - i with i < p then the units digit of n in base p is i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1.H1 := by
  intro n p i hi hin hd
  obtain ⟨c, hc⟩ := hd
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
