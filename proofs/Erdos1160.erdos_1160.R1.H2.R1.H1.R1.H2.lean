import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1
/-!
Doubling the order does not decrease the number of groups.
-/
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1.H2 := by
  intro m hm
  have h := OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
  have eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  simpa [eq] using h
