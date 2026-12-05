import OMAReductions.R_Erdos396_erdos_396_R42

private lemma r42_centralBinom_fact (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
        ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcb_mul : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith [mul_assoc (Nat.choose (2 * n) n) n.factorial n.factorial]
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfac_cb : (n.centralBinom).factorization p +
      2 * (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f p)
      (Nat.factorization_mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)))
    rw [hcb_mul, Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h
    simp only [Finsupp.add_apply] at h
    omega
  set N := Nat.log p (2 * n) + 1
  have hlt_2n : Nat.log p (2 * n) < N := Nat.lt_succ_self _
  have hlt_n : Nat.log p n < N := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlt_2n
  have hv_2n : ((2 * n).factorial).factorization p = ∑ j ∈ Finset.Ico 1 N, (2 * n) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt_2n]
  have hv_n : (n.factorial).factorization p = ∑ j ∈ Finset.Ico 1 N, n / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt_n]
  have hterm_le : ∀ j ∈ Finset.Ico 1 N, 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
    intro j _
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    rw [Nat.le_div_iff_mul_le hpos]
    have h1 := Nat.div_mul_le_self n (p ^ j)
    nlinarith
  have hsum_add : (∑ j ∈ Finset.Ico 1 N, ((2 * n) / p ^ j - 2 * (n / p ^ j))) +
      2 * (∑ j ∈ Finset.Ico 1 N, n / p ^ j) = ∑ j ∈ Finset.Ico 1 N, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := hterm_le j hj
    omega
  omega

private lemma r42_two_mul_div_sub (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hdiv := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by linarith
  rw [h2n, Nat.mul_add_div hd]
  split_ifs with h
  · have hq : (2 * (n % d)) / d = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    omega
  · have hq : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

private lemma r42_fact_eq_of_mod_pow {p a x y : ℕ} (hp : p.Prime)
    (hy_pos : 0 < y) (hy_lt : y < p ^ a) (hmod : x % p ^ a = y) :
    x.factorization p = y.factorization p := by
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hmod; omega
  have hy_ne : y ≠ 0 := by omega
  have hlt_a_y : y.factorization p < a := by
    by_contra hge
    have hdvd : p ^ a ∣ y := (hp.pow_dvd_iff_le_factorization hy_ne).mpr (by omega)
    have := Nat.le_of_dvd hy_pos hdvd
    omega
  have hlt_a_x : x.factorization p < a := by
    by_contra hge
    have hdvd : p ^ a ∣ x := (hp.pow_dvd_iff_le_factorization hx_ne).mpr (by omega)
    have h0 : x % p ^ a = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hdvd_iff : ∀ e : ℕ, e ≤ a → (p ^ e ∣ x ↔ p ^ e ∣ y) := by
    intro e hea
    have hpe : p ^ e ∣ p ^ a := Nat.pow_dvd_pow p hea
    have hmod_e : x % p ^ e = y % p ^ e := by rw [← hmod, Nat.mod_mod_of_dvd x hpe]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod_e]
  have h1 : x.factorization p ≤ y.factorization p := by
    have hx_dvd : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
    have hy_dvd : p ^ (x.factorization p) ∣ y := (hdvd_iff _ (by omega)).mp hx_dvd
    exact (hp.pow_dvd_iff_le_factorization hy_ne).mp hy_dvd
  have h2 : y.factorization p ≤ x.factorization p := by
    have hy_dvd : p ^ (y.factorization p) ∣ y := Nat.ordProj_dvd y p
    have hx_dvd : p ^ (y.factorization p) ∣ x := (hdvd_iff _ (by omega)).mpr hy_dvd
    exact (hp.pow_dvd_iff_le_factorization hx_ne).mp hx_dvd
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42.H1 := by
  have hpart1 : ∀ p n a r : ℕ, p.Prime → p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a →
      r ≤ (n.centralBinom).factorization p := by
    intro p n a r hp hrem
    by_cases hr0 : r = 0
    · omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have hpar_ge : 2 * p ^ a ≤ p ^ (a + r) := by
      have h1 : p ^ (a + 1) ≤ p ^ (a + r) := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right (p ^ a) hp2
      rw [pow_succ'] at h1; linarith
    have h2n_ge : p ^ (a + r) ≤ 2 * n := by
      have hmod_le : n % p ^ (a + r) ≤ n := Nat.mod_le n _
      omega
    have hlog : a + r ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n_ge
    rw [r42_centralBinom_fact p n hp]
    have hsub : Finset.Ico (a + 1) (a + r + 1) ⊆ Finset.Ico 1 (Nat.log p (2 * n) + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    have hcard : (Finset.Ico (a + 1) (a + r + 1)).card = r := by rw [Nat.card_Ico]; omega
    calc r = ∑ _j ∈ Finset.Ico (a + 1) (a + r + 1), 1 := by simp [hcard]
      _ ≤ ∑ j ∈ Finset.Ico (a + 1) (a + r + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [Finset.mem_Ico] at hj
          rw [r42_two_mul_div_sub n (p ^ j) (pow_pos hp.pos j)]
          have hpj_ge : 2 * p ^ a ≤ p ^ j := by
            have h1 : p ^ (a + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
            have h2 : 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right (p ^ a) hp2
            rw [pow_succ'] at h1; linarith
          have hpj_dvd : p ^ j ∣ p ^ (a + r) := Nat.pow_dvd_pow p (by omega)
          set t := p ^ (a + r) - n % p ^ (a + r)
          have hmod_lt : n % p ^ (a + r) < p ^ (a + r) := Nat.mod_lt n (pow_pos hp.pos _)
          have ht_pos : 1 ≤ t := by omega
          have ht_le : t ≤ p ^ a := by omega
          have hnt_dvd : p ^ j ∣ n + t := by
            have h1 : n + t = (n / p ^ (a + r) + 1) * p ^ (a + r) := by
              have hdiv := Nat.div_add_mod' n (p ^ (a + r))
              have : n % p ^ (a + r) + t = p ^ (a + r) := by omega
              linarith
            exact dvd_trans hpj_dvd ⟨n / p ^ (a + r) + 1, by rw [h1, mul_comm]⟩
          have hmod_j : n % p ^ j = p ^ j - t := by
            obtain ⟨q, hq⟩ := hnt_dvd
            have hq_pos : 1 ≤ q := by
              by_contra hq0
              have : q = 0 := by omega
              rw [this, mul_zero] at hq; omega
            have hn_eq : n = (q - 1) * p ^ j + (p ^ j - t) := by
              have h1 : q * p ^ j = (q - 1) * p ^ j + p ^ j := by
                cases q with
                | zero => omega
                | succ q' => simp [Nat.succ_mul]
              have ht_lt : t < p ^ j := by omega
              rw [mul_comm] at hq; omega
            rw [hn_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [if_pos (by omega)]
      _ ≤ ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
          Finset.sum_le_sum_of_subset hsub
  have hpart2 : ∀ p k n a : ℕ, p.Prime → k < n → k + 1 < p ^ a →
      n % p ^ (a + ((k + 1).factorial).factorization p) =
        (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1) →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p ∧
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p := by
    intro p k n a hp hkn hka hmod_ar
    set r := ((k + 1).factorial).factorization p
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hmod_a : n % p ^ a = k + 1 := by
      have hpa_dvd : p ^ a ∣ p ^ (a + r) := Nat.pow_dvd_pow p (by omega)
      calc n % p ^ a = (n % p ^ (a + r)) % p ^ a := (Nat.mod_mod_of_dvd n hpa_dvd).symm
        _ = ((p ^ r - 1) * p ^ a + (k + 1)) % p ^ a := by rw [hmod_ar]
        _ = (k + 1) % p ^ a := Nat.mul_add_mod_self_right _ _ _
        _ = k + 1 := Nat.mod_eq_of_lt hka
    have hdesc_eq : (n.descFactorial (k + 1)).factorization p = r := by
      rw [Nat.descFactorial_eq_prod_range]
      have hprod_n : (∏ i ∈ Finset.range (k + 1), (n - i)).factorization p =
          ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
        rw [Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
        simp [Finsupp.finset_sum_apply]
      have hfac_eq : (k + 1).factorial = ∏ i ∈ Finset.range (k + 1), (k + 1 - i) := by
        have h1 : (k + 1).descFactorial (k + 1) = (k + 1).factorial := Nat.descFactorial_self (k + 1)
        rw [← h1, Nat.descFactorial_eq_prod_range]
      have hprod_k : ((k + 1).factorial).factorization p =
          ∑ i ∈ Finset.range (k + 1), (k + 1 - i).factorization p := by
        rw [hfac_eq, Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
        simp [Finsupp.finset_sum_apply]
      rw [hprod_n]
      dsimp only [r]
      rw [hprod_k]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hmod_i : (n - i) % p ^ a = k + 1 - i := by
        have hdiv := Nat.div_add_mod' n (p ^ a)
        have hni_eq : n - i = (n / p ^ a) * p ^ a + (k + 1 - i) := by omega
        rw [hni_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact r42_fact_eq_of_mod_pow hp (by omega) (by omega) hmod_i
    have hcb_ge : r ≤ (n.centralBinom).factorization p := by
      apply hpart1 p n a r hp
      rw [hmod_ar]
      have hmul : (p ^ r - 1) * p ^ a + p ^ a = p ^ (a + r) := by
        rw [pow_add, mul_comm (p ^ a) (p ^ r)]
        have : p ^ r - 1 + 1 = p ^ r := by omega
        calc (p ^ r - 1) * p ^ a + p ^ a = (p ^ r - 1 + 1) * p ^ a := by ring
          _ = p ^ r * p ^ a := by rw [this]
      omega
    exact ⟨hdesc_eq, hdesc_eq ▸ hcb_ge⟩
  refine ⟨hpart1, hpart2, ?_⟩
  intro k n hkn hall
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  intro p
  by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
    rcases hall p hpp hpdvd with ⟨a, hka, hmod_ar⟩ | hle
    · exact (hpart2 p k n a hpp hkn hka hmod_ar).2
    · exact hle
  · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.notMem_support_iff.mp hp
    omega
