import OMAReductions.R_Erdos396_erdos_396_R40

private lemma r40_fact_val_sum (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p m < b) :
    (m.factorial).factorization p = ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial hb

private lemma div_sub_carry (n m d : ℕ) (hd : 0 < d) (hmn : m ≤ n) :
    n / d - (m / d + (n - m) / d) = if n % d < m % d then 1 else 0 := by
  have hn := Nat.div_add_mod n d
  have hm := Nat.div_add_mod m d
  have hrn : n % d < d := Nat.mod_lt n hd
  have hrm : m % d < d := Nat.mod_lt m hd
  have hq : m / d ≤ n / d := Nat.div_le_div_right hmn
  split_ifs with hlt
  · have hqlt : m / d < n / d := by
      by_contra hnot
      have heq : m / d = n / d := by omega
      nlinarith
    have hsub : n - m = d * (n / d - m / d - 1) + (d + n % d - m % d) := by
      have hdm : d * (n / d) = d * (m / d) + d * (n / d - m / d - 1) + d := by
        have h1 : n / d = m / d + (n / d - m / d - 1) + 1 := by omega
        calc d * (n / d) = d * (m / d + (n / d - m / d - 1) + 1) := congrArg (d * ·) h1
          _ = d * (m / d) + d * (n / d - m / d - 1) + d := by ring
      have hadd : n = m + (d * (n / d - m / d - 1) + (d + n % d - m % d)) := by omega
      omega
    have hdiv : (n - m) / d = n / d - m / d - 1 := by
      have hz : (d + n % d - m % d) / d = 0 := Nat.div_eq_of_lt (by omega)
      rw [hsub, Nat.mul_add_div hd, hz, add_zero]
    omega
  · have hsub : n - m = d * (n / d - m / d) + (n % d - m % d) := by
      have : d * (n / d) = d * (m / d) + d * (n / d - m / d) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hq]
      omega
    have hdiv : (n - m) / d = n / d - m / d := by
      have hz : (n % d - m % d) / d = 0 := Nat.div_eq_of_lt (by omega)
      rw [hsub, Nat.mul_add_div hd, hz, add_zero]
    omega

private lemma cb_val_card (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  set B := Nat.log p (2 * n) + 1
  have hlog2n : Nat.log p (2 * n) < B := Nat.lt_succ_self _
  have hlogn : Nat.log p n < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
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
  have hsum_add : (∑ j ∈ Finset.Ico 1 B, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0)) +
      2 * (∑ j ∈ Finset.Ico 1 B, n / p ^ j) = ∑ j ∈ Finset.Ico 1 B, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    set d := p ^ j
    have hd : 0 < d := pow_pos hp.pos j
    have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      have := Nat.div_add_mod n d; linarith
    have hdiv2 : (2 * n) / d = 2 * (n / d) + (2 * (n % d)) / d := by
      rw [h2n, Nat.mul_add_div hd]
    have hrm : n % d < d := Nat.mod_lt n hd
    split_ifs with hle
    · have h1 : 1 ≤ (2 * (n % d)) / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      have h2 : (2 * (n % d)) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
      omega
    · have h0 : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
      omega
  rw [← r40_fact_val_sum p (2 * n) B hp hlog2n, ← r40_fact_val_sum p n B hp hlogn] at hsum_add
  rw [Finset.card_filter]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  have hchoose : ∀ k n p : ℕ, k < n → p.Prime →
      (n.choose (k + 1)).factorization p =
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => n % p ^ j < (k + 1) % p ^ j)).card := by
    intro k n p hkn hp
    set m := k + 1
    have hmn : m ≤ n := by omega
    set B := Nat.log p (2 * n) + 1
    have hlog2n : Nat.log p (2 * n) < B := Nat.lt_succ_self _
    have hlogn : Nat.log p n < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hlogm : Nat.log p m < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hlogsub : Nat.log p (n - m) < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hch_mul : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hmn
      linarith [mul_assoc (n.choose m) m.factorial (n - m).factorial]
    have hch_ne : n.choose m ≠ 0 := (Nat.choose_pos hmn).ne'
    have hfac_ch : (n.choose m).factorization p +
        ((m.factorial).factorization p + ((n - m).factorial).factorization p) =
        (n.factorial).factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p)
        (Nat.factorization_mul hch_ne (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero (n - m))))
      rw [hch_mul, Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero (n - m))] at h
      simp only [Finsupp.add_apply] at h
      omega
    have hsum_add : (∑ j ∈ Finset.Ico 1 B, (if n % p ^ j < m % p ^ j then 1 else 0)) +
        ((∑ j ∈ Finset.Ico 1 B, m / p ^ j) + ∑ j ∈ Finset.Ico 1 B, (n - m) / p ^ j) =
        ∑ j ∈ Finset.Ico 1 B, n / p ^ j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : 0 < p ^ j := pow_pos hp.pos j
      have hc := div_sub_carry n m (p ^ j) hd hmn
      have hle : m / p ^ j + (n - m) / p ^ j ≤ n / p ^ j := by
        have hm1 := Nat.div_mul_le_self m (p ^ j)
        have hm2 := Nat.div_mul_le_self (n - m) (p ^ j)
        exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.add_mul]; omega)
      omega
    rw [← r40_fact_val_sum p m B hp hlogm, ← r40_fact_val_sum p (n - m) B hp hlogsub,
      ← r40_fact_val_sum p n B hp hlogn] at hsum_add
    rw [Finset.card_filter]
    omega
  have hlarge_eq : ∀ k n p : ℕ, k < n → p.Prime → 2 * (k + 1) ≤ p →
      (n.descFactorial (k + 1)).factorization p =
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)).card := by
    intro k n p hkn hp h2kp
    have hdesc_eq : n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    have hch_ne : n.choose (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hfac_zero : ((k + 1).factorial).factorization p = 0 := by
      have hndvd : ¬ p ∣ (k + 1).factorial := by
        rw [hp.dvd_factorial]
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    have hval : (n.descFactorial (k + 1)).factorization p = (n.choose (k + 1)).factorization p := by
      rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero _) hch_ne, Finsupp.add_apply, hfac_zero, zero_add]
    rw [hval, hchoose k n p hkn hp]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hple : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj1
    rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ j)]
  have hpart2 : ∀ k n p : ℕ, k < n → p.Prime → 2 * (k + 1) ≤ p →
      (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
        Nat.log p (2 * n) ∧
      ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
        p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) := by
    intro k n p hkn hp h2kp
    set I := Finset.Ico 1 (Nat.log p (2 * n) + 1)
    set A := I.filter (fun j => n % p ^ j < k + 1)
    set Bset := I.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))
    have hdisj : Disjoint A Bset := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hjA).1).1
      have h1 : n % p ^ j < k + 1 := (Finset.mem_filter.mp hjA).2
      have h2 : p ^ j ≤ 2 * (n % p ^ j) := (Finset.mem_filter.mp hjB).2
      have hple : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj1
      omega
    have hcard_le : A.card + Bset.card ≤ Nat.log p (2 * n) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hsub : A ∪ Bset ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc (A ∪ Bset).card ≤ I.card := Finset.card_le_card hsub
        _ = Nat.log p (2 * n) := by simp [I]
    have hsum_le : (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
        Nat.log p (2 * n) := by
      rw [hlarge_eq k n p hkn hp h2kp, cb_val_card p n hp]
      exact hcard_le
    refine ⟨hsum_le, fun hle => ?_⟩
    have h2le : 2 * (n.descFactorial (k + 1)).factorization p ≤ Nat.log p (2 * n) := by omega
    calc p ^ (2 * (n.descFactorial (k + 1)).factorization p)
        ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos h2le
      _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
  refine ⟨hchoose, hpart2, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle
    refine ⟨fun p _ _ => hle p, fun p hp h2kp => ?_⟩
    rw [← hlarge_eq k n p hkn hp h2kp, ← cb_val_card p n hp]
    exact hle p
  · rintro ⟨hsmall, hbig⟩ p
    by_cases hp : p.Prime
    · by_cases hlt : p < 2 * (k + 1)
      · exact hsmall p hp hlt
      · rw [hlarge_eq k n p hkn hp (by omega), cb_val_card p n hp]
        exact hbig p hp (by omega)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
