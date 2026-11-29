import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp hp3
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ 1 + p := even_iff_two_dvd.mp (by rw [add_comm]; exact hodd.add_one)
  have hkey : ∀ m : ℕ, 2 ^ m ∣ 1 + p ↔ m ≤ (1 + p).factorization 2 :=
    fun m => (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 2) (by omega))
  have h2p : 2 ^ 1 ∣ 1 + p := by rw [pow_one]; exact h2
  refine ⟨(hkey 1).mp h2p, fun h3 => ?_, fun h1 => ?_⟩
  · have h4 : 4 ∣ 1 + p := by
      have hmod : (1 + p) % 4 = 0 := by rw [Nat.add_mod, h3]
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [show (4 : ℕ) = 2 ^ 2 from by norm_num] at h4
    exact (hkey 2).mp h4
  · have h4 : ¬ 4 ∣ 1 + p := by
      intro hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, h1] at hmod
      norm_num at hmod
    have hge1 : 1 ≤ (1 + p).factorization 2 := (hkey 1).mp h2p
    have hlt2 : ¬ 2 ≤ (1 + p).factorization 2 := by
      intro hc
      apply h4
      rw [show (4 : ℕ) = 2 ^ 2 from by norm_num]
      exact (hkey 2).mpr hc
    omega

