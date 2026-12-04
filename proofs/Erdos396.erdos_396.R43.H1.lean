import OMAReductions.R_Erdos396_erdos_396_R43

private lemma r43_centralBinom_fact (p n : ℕ) (hp : p.Prime) :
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

private lemma r43_two_mul_div_sub (p n d : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hdiv := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by linarith
  rw [h2n, Nat.mul_add_div hd]
  split_ifs with h
  · have hq : (2 * (n % d)) / d = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega
  · have hq : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := by
  have hpart1 : ∀ p n L : ℕ, p.Prime →
      (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
      (∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j) ∧
      (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L ∧
      (2 * n < p ^ L → ¬ p ∣ n.centralBinom) := by
    intro p n L hp hdig
    have hrem : ∀ j : ℕ, 1 ≤ j → j ≤ L → 2 * (n % p ^ j) < p ^ j := by
      intro j hj1
      induction j with
      | zero => omega
      | succ m ih =>
        intro hmL
        by_cases hm0 : m = 0
        · subst hm0
          have h0 := hdig 0 (by omega)
          simpa using h0
        · have ihm : 2 * (n % p ^ m) < p ^ m := ih (by omega) (by omega)
          have hdm : 2 * ((n / p ^ m) % p) < p := hdig m (by omega)
          have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
          have hdecomp : n % p ^ (m + 1) = ((n / p ^ m) % p) * p ^ m + n % p ^ m := by
            have h1 : n = (n / p ^ m) * p ^ m + n % p ^ m := (Nat.div_add_mod' n (p ^ m)).symm
            have h2 : n / p ^ m = ((n / p ^ m) / p) * p + (n / p ^ m) % p :=
              (Nat.div_add_mod' (n / p ^ m) p).symm
            have h3 : n = ((n / p ^ m) / p) * p ^ (m + 1) +
                (((n / p ^ m) % p) * p ^ m + n % p ^ m) := by
              calc n = (n / p ^ m) * p ^ m + n % p ^ m := h1
                _ = (((n / p ^ m) / p) * p + (n / p ^ m) % p) * p ^ m + n % p ^ m := congrArg (· * p ^ m + n % p ^ m) h2
                _ = ((n / p ^ m) / p) * (p ^ m * p) + (((n / p ^ m) % p) * p ^ m + n % p ^ m) := by ring
                _ = ((n / p ^ m) / p) * p ^ (m + 1) + (((n / p ^ m) % p) * p ^ m + n % p ^ m) := by
                  rw [pow_succ]
            have hlt : ((n / p ^ m) % p) * p ^ m + n % p ^ m < p ^ (m + 1) := by
              have hmod1 : n % p ^ m < p ^ m := Nat.mod_lt n hpm_pos
              have hmod2 : (n / p ^ m) % p < p := Nat.mod_lt _ hp.pos
              have hle : ((n / p ^ m) % p + 1) * p ^ m ≤ p * p ^ m :=
                Nat.mul_le_mul_right (p ^ m) (by omega)
              rw [add_mul, one_mul] at hle; rw [pow_succ']; linarith
            conv_lhs => rw [h3]
            rw [mul_comm ((n / p ^ m) / p) (p ^ (m + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          rw [hdecomp, pow_succ']
          have hmul : 2 * ((n / p ^ m) % p) + 1 ≤ p := by omega
          have hmul2 : (2 * ((n / p ^ m) % p) + 1) * p ^ m ≤ p * p ^ m :=
            Nat.mul_le_mul_right (p ^ m) hmul
          linarith
    have hpart1a : ∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact hrem j hj.1 (by omega)
    have hpart1b : (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L := by
      rw [r43_centralBinom_fact p n hp]
      set N := Nat.log p (2 * n) + 1
      calc ∑ j ∈ Finset.Ico 1 N, ((2 * n) / p ^ j - 2 * (n / p ^ j))
          ≤ ∑ j ∈ Finset.Ico 1 N, (if L + 1 ≤ j then 1 else 0) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [r43_two_mul_div_sub p n (p ^ j) (pow_pos hp.pos j)]
            rw [Finset.mem_Ico] at hj
            by_cases hjL : L + 1 ≤ j
            · rw [if_pos hjL]; split_ifs <;> omega
            · rw [if_neg hjL]
              have hlt : 2 * (n % p ^ j) < p ^ j := hrem j hj.1 (by omega)
              rw [if_neg (by omega)]
        _ = (Finset.Ico (L + 1) N).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_Ico]
            omega
        _ = Nat.log p (2 * n) - L := by
            rw [Nat.card_Ico]; omega
    have hpart1c : 2 * n < p ^ L → ¬ p ∣ n.centralBinom := by
      intro hlt hdvd
      have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
      have hpos : 0 < (n.centralBinom).factorization p := hp.factorization_pos_of_dvd hcb_ne hdvd
      by_cases hn0 : n = 0
      · subst hn0; simp at hdvd; exact hp.ne_one hdvd
      · have hlog : Nat.log p (2 * n) < L := Nat.log_lt_of_lt_pow (by omega) hlt
        omega
    exact ⟨hpart1a, hpart1b, hpart1c⟩
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  constructor
  · intro hdvd
    refine ⟨?_, hdvd⟩
    intro p L hp hpdvd hdig
    have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
      have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
      intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
    have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hpos : 0 < (n.descFactorial (k + 1)).factorization p :=
      hp.factorization_pos_of_dvd hdesc_ne hpdvd
    have hle_cb : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p :=
      (Nat.factorization_le_iff_dvd hdesc_ne hcb_ne).mpr hdvd p
    have hcb_le := (hpart1 p n L hp hdig).2.1
    have hsum_le : L + (n.descFactorial (k + 1)).factorization p ≤ Nat.log p (2 * n) := by omega
    calc p ^ (L + (n.descFactorial (k + 1)).factorization p)
        ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos hsum_le
      _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
  · exact fun h => h.2
