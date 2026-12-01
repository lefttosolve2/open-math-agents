import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro t i hi
  rw [Finset.mem_range] at hi
  have h18 : 649 ≤ 2431 * Nat.factorial 18 / 18 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    norm_num [Nat.factorial]
  have hf : 2431 * Nat.factorial 18 / 18 ≤ 2431 * Nat.factorial 18 / (i + 1) :=
    Nat.div_le_div_left (by omega) (by omega)
  have hm : 2431 * Nat.factorial 18 / (i + 1) ≤ 2431 * Nat.factorial 18 / (i + 1) * (t + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega
