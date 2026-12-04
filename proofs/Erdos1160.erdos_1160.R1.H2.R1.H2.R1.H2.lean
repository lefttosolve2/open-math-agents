import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1

/-! The group count is nondecreasing between consecutive powers of two. -/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have hpow : (2 : ℕ) * 2 ^ (m - 1) = 2 ^ m :=
    calc
      2 * 2 ^ (m - 1) = 2 ^ ((m - 1) + 1) := (pow_succ' 2 (m - 1)).symm
      _ = 2 ^ m := by rw [Nat.sub_add_cancel hm]
  rw [← hpow]
  exact OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
