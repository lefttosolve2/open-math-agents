import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H1 := by
  intro p e hp hne hor
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 1 + p ^ e ≠ 0 := by omega
  have hoddP : Odd p := hp.odd_of_ne_two hne
  have htwo : 2 ∣ 1 + p ^ e := by
    rw [add_comm]
    exact even_iff_two_dvd.mp (Odd.add_one hoddP.pow)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 :=
    Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hoddP)
  have hsq : p ^ 2 % 4 = 1 := by
    rcases hp4 with h1 | h3
    · rw [pow_two, Nat.mul_mod, h1]
    · rw [pow_two, Nat.mul_mod, h3]
  have hpowsq : ∀ n, (p ^ 2) ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hmod2 : (1 + p ^ e) % 4 = 2 := by
    rcases hor with he | h1
    · have he2 : 2 ∣ e := even_iff_two_dvd.mp he
      rw [← Nat.mul_div_cancel' he2, pow_mul, Nat.add_mod, hpowsq]
    · have hpow : ∀ t, p ^ t % 4 = 1 := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ, Nat.mul_mod, ih, h1]
      rw [Nat.add_mod, hpow]
  have hnot4 : ¬ 4 ∣ 1 + p ^ e := by
    intro hdv
    have : (1 + p ^ e) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdv
    omega
  rw [Nat.factorization_def _ Nat.prime_two]
  have hle : 1 ≤ padicValNat 2 (1 + p ^ e) :=
    (padicValNat_dvd_iff_le hpos).mp htwo
  have hlt : ¬ 2 ≤ padicValNat 2 (1 + p ^ e) := by
    intro hv
    exact hnot4 ((padicValNat_dvd_iff_le hpos).mpr hv)
  omega
