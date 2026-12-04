import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2.R1
-- Credit: @akohlgould

private lemma prod_range_succ_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, (i + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdvd
  set M := (k + 1).factorial
  have hM_ne : M ≠ 0 := Nat.factorial_ne_zero _
  have hp_dvd_M : p ∣ M := hp.dvd_factorial.mpr hpk
  set v := M.factorization p
  have hv_pos : 0 < v := Nat.Prime.factorization_pos_of_dvd hp hM_ne hp_dvd_M
  have hpv_dvd_M : p ^ v ∣ M := Nat.ordProj_dvd M p
  have hpow_dvd_M : p ^ (2 * v) ∣ M ^ 2 := by
    rw [mul_comm, Nat.pow_mul]
    exact Nat.pow_dvd_pow_of_dvd hpv_dvd_M 2
  have hpow_dvd_n1 : p ^ (2 * v) ∣ n + 1 := dvd_trans hpow_dvd_M hdvd
  have h_lhs : (Nat.descFactorial n (k + 1)).factorization p ≤ 2 * v := by
    rw [Nat.descFactorial_eq_prod_range]
    have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      omega
    rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (n - i).factorization p ≤ (i + 1).factorization p := by
      intro i hi
      rw [Finset.mem_range] at hi
      set e := (n - i).factorization p
      have he_le_v : e ≤ v := by
        by_contra hlt
        push_neg at hlt
        have hv1_le_e : v + 1 ≤ e := hlt
        have hv1_le_2v : v + 1 ≤ 2 * v := by omega
        have hdvd1 : p ^ (v + 1) ∣ n + 1 :=
          dvd_trans (Nat.pow_dvd_pow p hv1_le_2v) hpow_dvd_n1
        have hdvd2 : p ^ (v + 1) ∣ n - i :=
          dvd_trans (Nat.pow_dvd_pow p hv1_le_e) (Nat.ordProj_dvd (n - i) p)
        have hadd : n + 1 = (n - i) + (i + 1) := by omega
        have hdvd3 : p ^ (v + 1) ∣ i + 1 := by
          rw [hadd] at hdvd1
          exact (Nat.dvd_add_right hdvd2).mp hdvd1
        have hi1_dvd_M : i + 1 ∣ M := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
        have hle_v : v + 1 ≤ v :=
          (hp.pow_dvd_iff_le_factorization hM_ne).mp (dvd_trans hdvd3 hi1_dvd_M)
        omega
      have he_le_2v : e ≤ 2 * v := by omega
      have hdvd1 : p ^ e ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p he_le_2v) hpow_dvd_n1
      have hdvd2 : p ^ e ∣ n - i := Nat.ordProj_dvd (n - i) p
      have hadd : n + 1 = (n - i) + (i + 1) := by omega
      have hdvd3 : p ^ e ∣ i + 1 := by
        rw [hadd] at hdvd1
        exact (Nat.dvd_add_right hdvd2).mp hdvd1
      exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp hdvd3
    have hsum := Finset.sum_le_sum hterm
    have hne2 : ∀ i ∈ Finset.range (k + 1), i + 1 ≠ 0 := fun i _ => Nat.succ_ne_zero i
    have hprod_fact : ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p = v := by
      rw [← Finsupp.finset_sum_apply, ← Nat.factorization_prod hne2, prod_range_succ_eq_factorial]
    omega
  have h_card : 2 * v ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    have hsub : Finset.Icc 1 (2 * v) ⊆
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
  exact le_trans h_lhs h_card
