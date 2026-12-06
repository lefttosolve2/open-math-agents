import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3

/-!
# Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H2.R3.H1

For an odd prime `p` and `e` with `e` even or `p ≡ 1 (mod 4)`,
`p ^ e ≡ 1 (mod 4)`, hence `1 + p ^ e ≡ 2 (mod 4)` and its 2-adic valuation is 1.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3.H1 := by
  intro p e hp hp2 hcond
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpow4 : p ^ e % 4 = 1 := by
    rcases hcond with he | hp4
    · obtain ⟨m, rfl⟩ := he
      obtain ⟨k, hk⟩ := hodd.pow (n := m)
      have hsq : (2 * k + 1) * (2 * k + 1) % 4 = 1 := by
        have : (2 * k + 1) * (2 * k + 1) = 4 * (k ^ 2 + k) + 1 := by ring
        rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]
      have hpe : p ^ (m + m) = p ^ m * p ^ m := pow_add p m m
      rw [hpe, hk]
      exact hsq
    · have h1 : p ≡ 1 [MOD 4] := by
        rw [Nat.ModEq]
        simpa using hp4
      have h2 := h1.pow e
      rw [Nat.ModEq] at h2
      simpa [one_pow] using h2
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    rw [Nat.add_mod, hpow4]
  obtain ⟨q, hq⟩ : ∃ q, 1 + p ^ e = 4 * q + 2 := by
    use (1 + p ^ e) / 4
    have := Nat.div_add_mod (1 + p ^ e) 4
    omega
  have hdvd : 2 ∣ 1 + p ^ e := ⟨2 * q + 1, by rw [hq]; ring⟩
  have hm_odd : Odd ((1 + p ^ e) / 2) :=
    ⟨q, Nat.div_eq_of_eq_mul_left (by norm_num : 0 < 2) (by rw [hq]; ring)⟩
  rw [Nat.factorization_def (1 + p ^ e) Nat.prime_two]
  have hmul : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := (Nat.mul_div_cancel' hdvd).symm
  have hmne : (1 + p ^ e) / 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := hm_odd
    omega
  have hne : ¬ 2 ∣ (1 + p ^ e) / 2 := by
    obtain ⟨k, hk⟩ := hm_odd
    intro hd
    obtain ⟨j, hj⟩ := hd
    rw [hk] at hj
    omega
  rw [hmul, padicValNat.mul (by norm_num) hmne, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hne]
