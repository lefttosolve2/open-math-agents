import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1

-- Step Erdos396.erdos_396.R7.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R7.H2.R1
-- Credit: @josusanmartin
-- If p ^ L divides n + 1 then the lowest L base-p digits of n are all p - 1, so n + n has at least L carries; Kummer's theorem in digit-sum form turns this into the stated inequality.

lemma oma_digit_sum_double (p n : ℕ) [Fact p.Prime] :
    (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum := by
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
  have h2 := sub_one_mul_padicValNat_factorial (p := p) n
  have hs1 := Nat.digit_sum_le p (2 * n)
  have hs2 := Nat.digit_sum_le p n
  have hd : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_left n n)
    simpa [two_mul] using h
  have hv : 2 * padicValNat p (Nat.factorial n) ≤ padicValNat p (Nat.factorial (2 * n)) := by
    have h3 := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero (2 * n))).mpr hd p
    rw [Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n), Finsupp.add_apply,
      Nat.factorization_def _ Fact.out, Nat.factorization_def _ Fact.out] at h3
    omega
  have hm := Nat.mul_le_mul_left (p - 1) hv
  have hm' : 2 * ((p - 1) * padicValNat p (Nat.factorial n)) ≤
      (p - 1) * padicValNat p (Nat.factorial (2 * n)) := by nlinarith [hm]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H2 := by
  intro p n L hp hn hL
  haveI : Fact p.Prime := ⟨hp⟩
  have hdd := oma_digit_sum_double p n
  have e : n + n = 2 * n := by ring
  have hkum := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [e] at hkum
  have key := padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1)
    (by rw [e]; exact Nat.lt_succ_self _)
  rw [e] at key
  have hLv : L ≤ padicValNat p ((2 * n).choose n) := by
    rw [key]
    have hsub : Finset.Icc 1 L ⊆ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      intro i hi
      obtain ⟨hi1, hiL⟩ := Finset.mem_Icc.mp hi
      have hpi : p ^ i ∣ n + 1 := (pow_dvd_pow p hiL).trans hL
      have hq : 2 ≤ p ^ i := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi1
      have hle1 : p ^ i ≤ n + 1 := Nat.le_of_dvd (by omega) hpi
      obtain ⟨c, hc⟩ := hpi
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc
          omega
        · exact h0
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hexp : p ^ i * (c' + 1) = p ^ i * c' + p ^ i := by ring
      have hn' : n = p ^ i * c' + (p ^ i - 1) := by omega
      have hmod : n % p ^ i = p ^ i - 1 := by
        conv_lhs => rw [hn']
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hlog : i ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, by omega⟩
    simpa using Finset.card_le_card hsub
  have hm := Nat.mul_le_mul_left (p - 1) hLv
  omega
