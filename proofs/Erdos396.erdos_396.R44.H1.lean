import OMAReductions.R_Erdos396_erdos_396_R44

private lemma legendre_cb (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hleg : ∀ m : ℕ, (p - 1) * (m.factorial).factorization p + (p.digits m).sum = m := fun m => by
    rw [Nat.factorization_def _ hp]
    have h := sub_one_mul_padicValNat_factorial (p := p) m
    have hle : (p.digits m).sum ≤ m := by
      clear h
      induction m using Nat.strong_induction_on with
      | h k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hk0), List.sum_cons]
          have hlt : k / p < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hp.one_lt
          have hdiv := Nat.div_add_mod k p
          have := ih (k / p) hlt
          have : k / p ≤ p * (k / p) := Nat.le_mul_of_pos_left _ hp.pos
          linarith
    omega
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
  have hn := hleg n
  have h2n := hleg (2 * n)
  have hmul : (p - 1) * (n.centralBinom).factorization p +
      2 * ((p - 1) * (n.factorial).factorization p) =
      (p - 1) * ((2 * n).factorial).factorization p := by
    have := congrArg ((p - 1) * ·) hfac_cb
    linarith
  omega

private lemma digits_sum_mul_pow (p r q : ℕ) (hp : 1 < p) :
    (p.digits (p ^ r * q)).sum = (p.digits q).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hq : q = 0
    · subst hq; simp
    · have hp_pos : 0 < p := by omega
      have hpos : 0 < p ^ (r + 1) * q := mul_pos (pow_pos hp_pos _) (Nat.pos_of_ne_zero hq)
      rw [Nat.digits_def' hp hpos, List.sum_cons]
      have hmod : (p ^ (r + 1) * q) % p = 0 := by
        rw [pow_succ, mul_assoc, show p ^ r * (p * q) = p * (p ^ r * q) by ring, Nat.mul_mod_right]
      have hdiv : (p ^ (r + 1) * q) / p = p ^ r * q := by
        rw [show p ^ (r + 1) * q = p * (p ^ r * q) by rw [pow_succ]; ring, Nat.mul_div_right _ hp_pos]
      rw [hmod, hdiv, zero_add, ih]

private lemma cb_scale_pow (p r q : ℕ) (hp : p.Prime) :
    ((p ^ r * q).centralBinom).factorization p = (q.centralBinom).factorization p := by
  have hp1 : 1 < p := hp.one_lt
  have hp_sub : 0 < p - 1 := by omega
  have h1 := legendre_cb p (p ^ r * q) hp
  have h2 := legendre_cb p q hp
  have hd1 := digits_sum_mul_pow p r q hp1
  have hd2 : (p.digits (2 * (p ^ r * q))).sum = (p.digits (2 * q)).sum := by
    rw [show 2 * (p ^ r * q) = p ^ r * (2 * q) by ring]
    exact digits_sum_mul_pow p r (2 * q) hp1
  have hmul : (p - 1) * ((p ^ r * q).centralBinom).factorization p =
      (p - 1) * (q.centralBinom).factorization p := by omega
  exact Nat.eq_of_mul_eq_mul_left hp_sub hmul

private lemma cb_pow_le_two_mul (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    p ^ (m.centralBinom).factorization p ≤ 2 * m := by
  haveI : Fact p.Prime := ⟨hp⟩
  set B := Nat.log p (2 * m) + 1
  have hcb_mul : m.centralBinom * (m.factorial * m.factorial) = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    linarith [mul_assoc (Nat.choose (2 * m) m) m.factorial m.factorial]
  have hcb_ne : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hfac_cb : (m.centralBinom).factorization p +
      2 * (m.factorial).factorization p = ((2 * m).factorial).factorization p := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f p)
      (Nat.factorization_mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)))
    rw [hcb_mul, Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)] at h
    simp only [Finsupp.add_apply] at h
    omega
  have hv1 : ((2 * m).factorial).factorization p = ∑ j ∈ Finset.Ico 1 B, (2 * m) / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_self _)
  have hv2 : (m.factorial).factorization p = ∑ j ∈ Finset.Ico 1 B, m / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _))
  have hterm : ∀ j ∈ Finset.Ico 1 B, (2 * m) / p ^ j ≤ 2 * (m / p ^ j) + 1 := by
    intro j _
    set d := p ^ j
    have hd : 0 < d := pow_pos hp.pos j
    have h1 := Nat.div_add_mod m d
    have h2 := Nat.mod_lt m hd
    have h2m : 2 * m = d * (2 * (m / d)) + 2 * (m % d) := by linarith
    rw [h2m, Nat.mul_add_div hd]
    have hlt2 : (2 * (m % d)) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega
  have hsum_le : ∑ j ∈ Finset.Ico 1 B, (2 * m) / p ^ j ≤
      ∑ j ∈ Finset.Ico 1 B, (2 * (m / p ^ j) + 1) := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at hsum_le
  have hv_le : (m.centralBinom).factorization p ≤ Nat.log p (2 * m) := by omega
  calc p ^ (m.centralBinom).factorization p
      ≤ p ^ Nat.log p (2 * m) := Nat.pow_le_pow_right hp.pos hv_le
    _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  have hpart1 : ∀ p k n : ℕ, p.Prime → k < n →
      (n.centralBinom).factorization p =
        ((n / p ^ n.factorization p).centralBinom).factorization p ∧
      (k < p ^ n.factorization p →
        (n.descFactorial (k + 1)).factorization p =
          n.factorization p + (k.factorial).factorization p) := by
    intro p k n hp hkn
    set r := n.factorization p
    have hn_eq : p ^ r * (n / p ^ r) = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcb : (n.centralBinom).factorization p = ((n / p ^ r).centralBinom).factorization p := by
      conv_lhs => rw [← hn_eq]
      exact cb_scale_pow p r (n / p ^ r) hp
    refine ⟨hcb, fun hkpr => ?_⟩
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
    · simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : 0 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert h0not, Nat.sub_zero]
      congr 1
      have hfact_sum : ∑ i ∈ Finset.Icc 1 k, i.factorization p = (k.factorial).factorization p := by
        clear hcb hsplit h0not hkpr hn_eq hkn r
        induction k with
        | zero => simp
        | succ m ih =>
          have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), ih, Nat.factorial_succ,
            Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), Finsupp.add_apply]
      rw [← hfact_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      have hi_lt : i < p ^ r := lt_of_le_of_lt hik hkpr
      have hi_ne : i ≠ 0 := by omega
      have hni_ne : n - i ≠ 0 := by omega
      set vi := i.factorization p
      have hvi_lt : vi < r := by
        have hle : p ^ vi ≤ i := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i p)
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hi_lt)
      have hpr_dvd_n : p ^ r ∣ n := Nat.ordProj_dvd n p
      have hvi_dvd_ni : p ^ vi ∣ n - i :=
        Nat.dvd_sub ((Nat.pow_dvd_pow p hvi_lt.le).trans hpr_dvd_n) (Nat.ordProj_dvd i p)
      have hvi1_not_ni : ¬ p ^ (vi + 1) ∣ n - i := by
        intro hdiv
        have h1 : p ^ (vi + 1) ∣ n := (Nat.pow_dvd_pow p (by omega)).trans hpr_dvd_n
        have hadd : (n - i) + i = n := by omega
        have hi_dvd : p ^ (vi + 1) ∣ i := (Nat.dvd_add_right hdiv).mp (hadd.symm ▸ h1)
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hi_ne).mp hi_dvd
        omega
      have hge : vi ≤ (n - i).factorization p :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hni_ne).mp hvi_dvd_ni
      have hlt2 : (n - i).factorization p < vi + 1 := by
        by_contra hnot
        exact hvi1_not_ni ((Nat.Prime.pow_dvd_iff_le_factorization hp hni_ne).mpr (by omega))
      omega
    · intro i hi; have := Finset.mem_range.mp hi; omega
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  constructor
  · intro hdvd
    refine ⟨?_, hdvd⟩
    intro p hp hkpr
    have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
      have hm := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
      intro h0; rw [h0, mul_zero] at hm; exact Nat.factorial_ne_zero n hm.symm
    have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hle := (Nat.factorization_le_iff_dvd hdesc_ne hcb_ne).mpr hdvd p
    have ⟨hcb, hdesc⟩ := hpart1 p k n hp hkn
    rw [hdesc hkpr, hcb] at hle
    set r := n.factorization p
    set m := n / p ^ r
    have hm_mul : p ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero] at hm_mul; omega
    have hcb_le := cb_pow_le_two_mul p m hp hm_pos
    have h1 : p ^ (r + (k.factorial).factorization p) ≤ 2 * m :=
      (Nat.pow_le_pow_right hp.pos hle).trans hcb_le
    calc p ^ (2 * r + (k.factorial).factorization p)
        = p ^ r * p ^ (r + (k.factorial).factorization p) := by rw [← pow_add]; congr 1; omega
      _ ≤ p ^ r * (2 * m) := Nat.mul_le_mul_left (p ^ r) h1
      _ = 2 * (p ^ r * m) := by ring
      _ = 2 * n := by rw [hm_mul]
  · exact And.right
