import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2.R1
-- Credit: @akohlgould

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro p k n hp hpk hkn hdvd i hik
  by_cases hk : k = 0
  · subst hk
    have hi : i = 0 := Nat.le_zero.mp hik
    subst hi
    have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    have h2dvd : 2 ∣ n + 1 := by
      simpa using hdvd
    have hnotdvd : ¬ 2 ∣ n := by omega
    rw [Nat.sub_zero, Nat.factorization_eq_zero_of_not_dvd hnotdvd]
    exact Nat.zero_le _
  · set M := (2 * (k + 1)).factorial
    have hM_ne : M ≠ 0 := Nat.factorial_ne_zero _
    have hp_dvd_M : p ∣ M := hp.dvd_factorial.mpr hpk
    set v := M.factorization p
    have hv_pos : 0 < v := Nat.Prime.factorization_pos_of_dvd hp hM_ne hp_dvd_M
    have hpv_dvd_M : p ^ v ∣ M := Nat.ordProj_dvd M p
    have hpow_dvd_M : p ^ (v * (k + 1)) ∣ M ^ (k + 1) := by
      rw [Nat.pow_mul]
      exact Nat.pow_dvd_pow_of_dvd hpv_dvd_M (k + 1)
    have hpow_dvd_n1 : p ^ (v * (k + 1)) ∣ n + 1 := dvd_trans hpow_dvd_M hdvd
    have h_fact_le : (n - i).factorization p ≤ v * (k + 1) := by
      by_contra hlt
      push_neg at hlt
      have hdvd_ni : p ^ (v * (k + 1)) ∣ n - i :=
        dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hlt)) (Nat.ordProj_dvd (n - i) p)
      have hadd : n + 1 = (n - i) + (i + 1) := by omega
      have hdvd_i1 : p ^ (v * (k + 1)) ∣ i + 1 := by
        rw [hadd] at hpow_dvd_n1
        exact (Nat.dvd_add_right hdvd_ni).mp hpow_dvd_n1
      have hi1_dvd_M : i + 1 ∣ M := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
      have hdvd_M2 : p ^ (v * (k + 1)) ∣ M := dvd_trans hdvd_i1 hi1_dvd_M
      have hle_v : v * (k + 1) ≤ v :=
        (hp.pow_dvd_iff_le_factorization hM_ne).mp hdvd_M2
      have hk1 : 1 < k + 1 := by omega
      have hv_lt : v < v * (k + 1) := lt_mul_of_one_lt_right hv_pos hk1
      omega
    have h_card : v * (k + 1) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
      have hsub : Finset.Icc 1 (v * (k + 1)) ⊆
          (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Ico]
        have hpj_dvd : p ^ j ∣ n + 1 :=
          dvd_trans (Nat.pow_dvd_pow p hj.2) hpow_dvd_n1
        have hpj_ge2 : 2 ≤ p ^ j := by
          have : p ≤ p ^ j := Nat.le_self_pow (by omega) p
          exact le_trans hp.two_le this
        have hj_lt_pj : j < p ^ j := Nat.lt_pow_self hp.one_lt
        have hpj_le_n1 : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpj_dvd
        refine ⟨⟨hj.1, by omega⟩, ?_⟩
        obtain ⟨q, hq⟩ := hpj_dvd
        rcases q with _ | q
        · simp at hq
        · have hn_eq : n = p ^ j * q + (p ^ j - 1) := by
            have : p ^ j * (q + 1) = p ^ j * q + p ^ j := by ring
            omega
          rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    exact le_trans h_fact_le h_card
