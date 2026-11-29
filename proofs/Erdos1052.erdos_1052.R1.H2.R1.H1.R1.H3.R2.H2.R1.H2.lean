import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp hp5
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hd
    omega
  set r := p % 12 with hr
  have hr12 : r < 12 := Nat.mod_lt p (by norm_num)
  have h2 : r % 2 = 1 := by
    have hh := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 12)
    omega
  have h3' : r % 3 ≠ 0 := by
    have hh := Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)
    have hh3 : p % 3 ≠ 0 := by
      intro h0
      exact h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hp4 : p % 4 = r % 4 := (Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 12)).symm
  have hp6 : p % 6 = r % 6 := (Nat.mod_mod_of_dvd p (by norm_num : 6 ∣ 12)).symm
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩
  · have h0 : (1 + p) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h0
  · have h0 : (1 + p) % 6 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h0

