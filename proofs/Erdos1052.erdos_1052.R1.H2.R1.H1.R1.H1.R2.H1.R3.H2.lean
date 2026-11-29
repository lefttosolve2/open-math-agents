import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3

/-! Every unitary perfect number is even, has an odd prime divisor of 2^v_2(n) + 1,
and every prime q | 2^a + 1 satisfies 2^(v_2(a) + 1) | q - 1 by multiplicative order in (ZMod q)ˣ. -/

private lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra h2
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hcard : n.primeFactors.card ≤ 1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hv0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h2
    have hflt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
      ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp hpeq; subst hpeq; exact h2 (Nat.dvd_of_mem_primeFactors hp)
    rw [hflt, hv0] at h
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
  · rw [Finset.card_eq_zero] at hc0
    rw [hc0, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hn_eq : n = p ^ n.factorization p := by
      have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
      rw [hp_eq, Finset.prod_singleton] at hself
      exact hself.symm
    rw [hp_eq, Finset.prod_singleton] at hbal
    have hpe : 1 < p ^ n.factorization p := by
      have hp2 := (Nat.prime_of_mem_primeFactors hp_mem).two_le
      have hfpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp_mem) hpos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      calc 1 < 2 := by omega
        _ ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) hfpos
    omega

private lemma pow_two_succ_dvd_prime_sub_one {a q : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hdvd : q ∣ 2 ^ a + 1) : 2 ^ (padicValNat 2 a + 1) ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    have hodd : (2 ^ a + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    omega
  set k := padicValNat 2 a
  have h2k : 2 ^ k ∣ a := pow_padicValNat_dvd
  obtain ⟨m, hm⟩ := h2k
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨m', rfl⟩ := h2m
    have h2k1 : 2 ^ (k + 1) ∣ a := ⟨m', by rw [hm, pow_succ]; ring⟩
    have hle : k + 1 ≤ padicValNat 2 a :=
      (padicValNat_dvd_iff_le (by omega : a ≠ 0)).mp h2k1
    omega
  -- Work in (ZMod q)ˣ with x = (2 : ZMod q)^m
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) this
    have := hq.two_le
    omega
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ m) (pow_ne_zero m h2_ne)
  have hu_pow : u ^ (2 ^ k) = -1 := by
    ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← pow_mul, mul_comm, ← hm]
    have hcast : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hneg1_ne1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h1
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h1
    have h2z : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [hval]
        _ = 0 := by ring
    exact h2_ne h2z
  have hu_pow2 : u ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hu_pow]
    simp
  have hord_dvd : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hu_pow2
  have hord_not_dvd : ¬ orderOf u ∣ 2 ^ k := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hu_pow] at this
    exact hneg1_ne1 this
  obtain ⟨r, hr_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hr_eq : r = k + 1 := by
    by_contra hne
    have hr_lek : r ≤ k := by omega
    exact hord_not_dvd (hord_eq ▸ pow_dvd_pow 2 hr_lek)
  have hord_exact : orderOf u = 2 ^ (k + 1) := by rw [hord_eq, hr_eq]
  have hlag := orderOf_dvd_card (x := u)
  rw [hord_exact, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hlag
  exact hlag

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3.H2 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hv_pos : 1 ≤ padicValNat 2 n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using h2dvd)
  refine ⟨hv_pos, ?_, ?_⟩
  · have hgt1 : 1 < 2 ^ padicValNat 2 n + 1 := by
      have : 2 ≤ 2 ^ padicValNat 2 n :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by omega) hv_pos
      omega
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ padicValNat 2 n + 1 ≠ 1)
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      omega
    have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
    have hfac2 : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hbal, ← Nat.factorization_def n Nat.prime_two]
      exact Finset.dvd_prod_of_mem _ h2mem
    have hq2n : q ∣ 2 * n := hqd.trans (by rwa [add_comm] at hfac2)
    have hqn : q ∣ n := (hqp.dvd_mul.mp hq2n).resolve_left fun h => by
      have := Nat.le_of_dvd (by omega) h
      have := hqp.two_le
      omega
    exact ⟨q, Finset.mem_erase.mpr ⟨hq_ne2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hpos.ne'⟩⟩, hqd⟩
  · intro q hq hqd
    have hd := pow_two_succ_dvd_prime_sub_one hq (by omega) hqd
    have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
    have hle : 2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ≤ q - 1 := Nat.le_of_dvd hq_sub_pos hd
    exact ⟨hd, by omega⟩
