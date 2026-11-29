import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H3.R2
-- Credit: @johnturek
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R2.H3 := by
  intro a ha
  have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hnot : ¬ 2 ∣ (1 + 2 ^ a) := by
    intro h2
    have : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp h2
    omega
  have hfac : (1 + 2 ^ a).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot
  have hodd : Odd (2 ^ a + 1) := by
    rw [add_comm, Nat.odd_iff]
    have hne : (1 + 2 ^ a) % 2 ≠ 0 :=
      (Nat.dvd_iff_mod_eq_zero (m := 2) (n := 1 + 2 ^ a)).not.mp hnot
    have : (1 + 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨hfac, hodd⟩
