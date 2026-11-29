import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2
-- Credit: @mberkowitz03
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

lemma aux_mod (n q : ℕ) (h2 : 2 ≤ q) (hd : q ∣ n + 1) : q ≤ 2 * (n % q) := by
  have hq : 0 < q := by omega
  have h0 : (n + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hr := Nat.mod_lt n hq
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have ha := Nat.add_mod n 1 q
  rw [h1, h0] at ha
  by_cases hne : n % q + 1 < q
  · rw [Nat.mod_eq_of_lt hne] at ha
    omega
  · omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdiv j hj
  rw [Finset.mem_Icc] at hj
  have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdiv
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  exact aux_mod n (p ^ j) h2 hd
