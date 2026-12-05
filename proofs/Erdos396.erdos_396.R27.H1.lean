import OMAReductions.R_Erdos396_erdos_396_R27

private lemma r27_desc_eq_prod (n k : ℕ) (hkn : k < n) :
    n.descFactorial (k + 1) = ∏ m ∈ Finset.Icc (n - k) n, m := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := by omega
    rw [Nat.descFactorial_succ, ih n hk']
    have hsplit : Finset.Icc (n - (k + 1)) n = insert (n - (k + 1)) (Finset.Icc (n - k) n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n - (k + 1) ∉ Finset.Icc (n - k) n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.prod_insert hnotmem]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := by
  have hmid : ∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n < 3 * p → p ≤ n →
      (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
    intro n p hn hp h2n hpn
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hp2_gt : 2 * n < p ^ 2 := by
      have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
      rw [sq]
      omega
    have hv_cb : (n.centralBinom).factorization p = 0 := by
      have hcb_mul : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
        simpa [Nat.centralBinom, mul_assoc, two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      have hfact_add : (n.centralBinom).factorization p + 2 * (n.factorial).factorization p =
          ((2 * n).factorial).factorization p := by
        have h1 := congrArg (fun x => x.factorization p) hcb_mul
        rw [Nat.factorization_mul (Nat.centralBinom_pos n).ne' (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
          Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h1
        simp only [Finsupp.coe_add, Pi.add_apply] at h1
        omega
      haveI : Fact p.Prime := ⟨hp⟩
      have hlog1 : Nat.log p n = 1 := by
        apply Nat.log_eq_iff (Or.inr ⟨hp.one_lt, by omega⟩) |>.mpr
        exact ⟨by simpa using hpn, by rw [show 1 + 1 = 2 by rfl]; omega⟩
      have hlog2 : Nat.log p (2 * n) = 1 := by
        apply Nat.log_eq_iff (Or.inr ⟨hp.one_lt, by omega⟩) |>.mpr
        exact ⟨by simpa using (by omega : p ≤ 2 * n), by simpa [sq] using hp2_gt⟩
      have hv1 : (n.factorial).factorization p = 1 := by
        haveI : Fact p.Prime := ⟨hp⟩
        rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) (by omega), Finset.sum_Ico_succ_top (by decide)]
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hv2 : ((2 * n).factorial).factorization p = 2 := by
        haveI : Fact p.Prime := ⟨hp⟩
        rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) (by omega), Finset.sum_Ico_succ_top (by decide)]
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    refine ⟨hv_cb, fun hdvd => ?_⟩
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hdvd
    omega
  have hiff : ∀ k n p : ℕ, k < n → p.Prime → 2 * n < 3 * p →
      (p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n) := by
    intro k n p hkn hp h2n
    rw [r27_desc_eq_prod n k hkn, hp.prime.dvd_finset_prod_iff]
    constructor
    · rintro ⟨m, hm, hpm⟩
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
      obtain ⟨q, rfl⟩ := hpm
      have hq_pos : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hlo; omega
      have hq1 : q = 1 := by
        by_contra hne
        have hq2 : 2 ≤ q := by omega
        have : 2 * p ≤ p * q := by nlinarith
        omega
      rw [hq1, mul_one] at hm
      exact hm
    · intro hp_mem
      exact ⟨p, hp_mem, dvd_refl p⟩
  refine ⟨hmid, hiff, ?_⟩
  intro k n hn hkn h3k hdvd m hm hmp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have h2n : 2 * n < 3 * m := by omega
  have hmdvd : m ∣ n.descFactorial (k + 1) := (hiff k n m hkn hmp h2n).mpr hm
  exact (hmid n m hn hmp h2n hhi).2 (hmdvd.trans hdvd)
