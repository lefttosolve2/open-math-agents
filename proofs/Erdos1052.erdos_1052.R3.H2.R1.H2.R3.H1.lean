import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3
-- Credit: @tsik2011-dev

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H1 := by
  intro p e
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd (1 + p ^ e) (p ^ e) ∣ 1 + p ^ e := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (1 + p ^ e) (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (1 + p ^ e) (p ^ e) ∣ 1 := by
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨a - b, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
    omega
  have hle : Nat.gcd (1 + p ^ e) (p ^ e) ≤ 1 := Nat.le_of_dvd (by omega) h3
  have hpos : 0 < Nat.gcd (1 + p ^ e) (p ^ e) := Nat.gcd_pos_of_pos_left _ (by omega)
  omega
