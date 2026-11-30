import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R2

/-! Checked copy. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R2.H1 := by
  intro p e hp hne h
  have hodd : Odd p := (hp.eq_two_or_odd').resolve_left hne
  have hsq : ∀ m, Odd m → m ^ 2 % 4 = 1 := by
    intro m hm
    obtain ⟨t, ht⟩ := hm
    have hsq' : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [ht, hsq', add_comm, Nat.add_mul_mod_self_left]
  have hmod : (1 + p ^ e) % 4 = 2 := by
    rcases h with he | h1
    · obtain ⟨k, hk⟩ := he
      rw [hk, pow_add, ← pow_two, Nat.add_mod, hsq _ hodd.pow]
    · have hpow : ∀ n, p ^ n % 4 = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.mul_mod, ih, h1]
      rw [Nat.add_mod, hpow e]
  have hnz : 1 + p ^ e ≠ 0 := by omega
  have hdvd : 2 ∣ 1 + p ^ e := by
    have hsplit : 1 + p ^ e = 4 * ((1 + p ^ e) / 4) + 2 := by
      have := Nat.div_add_mod (1 + p ^ e) 4
      rw [hmod] at this
      exact this.symm
    rw [hsplit]
    refine Nat.dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _
    · decide
  have hnot : ¬ 4 ∣ 1 + p ^ e := by
    intro h4
    have : (1 + p ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rw [hmod] at this
    omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 2) hnz).mp hdvd
  have hlt : (1 + p ^ e).factorization 2 < 2 := by
    by_contra hge2
    have h2 : 2 ≤ (1 + p ^ e).factorization 2 := by omega
    have h4 : 4 ∣ 1 + p ^ e := by
      have hv := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hnz).mpr h2
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using hv
    exact hnot h4
  omega
