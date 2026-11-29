import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2
-- Credit: @josusanmartin
-- The 2-adic ledger a + 1 = sum of v2(1 + p ^ e) over odd p gives the count bound since v2(p + 1) is at least 1, 2, 3 according as p is odd, 3 mod 4, 7 mod 8; and splitting the unitary product 2n = prod (1 + p ^ e) into 2, P and Q, with 1 + 2 ^ a > 2 ^ a and 1 + q ^ e > q ^ e, gives prod over P of (p + 1) below 2 prod over P of p.

-- The first three helper lemmas (the unitary divisor sum as a product over prime powers) are adapted from
-- proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R1.H1.lean in this repository.
lemma oma_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

lemma oma_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

lemma oma_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [oma_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact oma_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := oma_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

lemma oma_prod_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← oma_usum n hn.2, hn.1]
  ring

lemma oma_two_n (n : ℕ) (hn : 0 < n) : (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  omega

lemma oma_odd_count (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hne : 2 * n ≠ 0 := by omega
  have hdiv : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun p => 1 + p ^ n.factorization p) ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hp'.2).odd_of_ne_two hp'.1
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdiv
  rw [oma_two_n n hn] at h1
  exact h1

lemma oma_even (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : 1 ≤ n.factorization 2 := by
  by_contra h0
  have hf0 : n.factorization 2 = 0 := by omega
  have hcount := oma_odd_count n hn h
  have h2 : 2 ∉ n.primeFactors := by
    intro hm
    have := Nat.prime_two.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    omega
  rw [Finset.erase_eq_self.mpr h2, hf0] at hcount
  have hself := oma_ppe n hn.ne'
  rcases Nat.eq_zero_or_pos n.primeFactors.card with hzero | hpos
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty] at h
    omega
  · have hc1 : n.primeFactors.card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
    rw [hq, Finset.prod_singleton] at h hself
    have hn1 : n = 1 := by omega
    rw [hn1] at hc1
    simp at hc1

lemma oma_two_mem (n : ℕ) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

lemma oma_odd_factor (n : ℕ) (ha : 1 ≤ n.factorization 2) : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
  obtain ⟨m, hm⟩ := (Nat.even_pow.mpr ⟨even_two, by omega⟩ : Even (2 ^ n.factorization 2))
  omega

lemma oma_structure (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have ha := oma_even n hn h
  refine ⟨ha, ?_⟩
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p)
    (oma_two_mem n ha)
  have hnm : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have e : 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) = 2 * n := by
      rw [pow_succ]
      nlinarith [hnm]
    rw [e, ← h, ← hsplit]
    exact Dvd.intro _ rfl
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (oma_odd_factor n ha)).symm
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd

lemma oma_two_ledger (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have ha := oma_even n hn h
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p)
    (oma_two_mem n ha)
  have hE : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have h12 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (oma_odd_factor n ha)
  have hEf : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finset_sum_apply]
  have hprod : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := hsplit.trans h
  have hL := congrArg (fun m : ℕ => m.factorization 2) hprod
  try beta_reduce at hL
  have h1ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  rw [Nat.factorization_mul h1ne hE, Finsupp.add_apply, h12, hEf, oma_two_n n hn,
    zero_add] at hL
  exact hL.symm

lemma oma_v2_lb (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    1 + (if p % 4 = 3 then 1 else 0) + (if p % 8 = 7 then 1 else 0) ≤ (1 + p).factorization 2 := by
  have hne : 1 + p ≠ 0 := by omega
  have hodd := hp.odd_of_ne_two h2
  have key : ∀ j : ℕ, 2 ^ j ∣ 1 + p → j ≤ (1 + p).factorization 2 :=
    fun j hj => (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hj
  obtain ⟨t, ht⟩ := hodd
  by_cases h8 : p % 8 = 7
  · have h4 : p % 4 = 3 := by omega
    rw [if_pos h4, if_pos h8]
    exact key 3 (by norm_num; omega)
  · rw [if_neg h8]
    by_cases h4 : p % 4 = 3
    · rw [if_pos h4]
      exact key 2 (by norm_num; omega)
    · rw [if_neg h4]
      exact key 1 (by norm_num; omega)

lemma oma_v2_lb1 (q e : ℕ) (hq : q.Prime) (h2 : q ≠ 2) : 1 ≤ (1 + q ^ e).factorization 2 := by
  have hne : 1 + q ^ e ≠ 0 := by positivity
  obtain ⟨t, ht⟩ := (hq.odd_of_ne_two h2).pow (n := e)
  have : 2 ^ 1 ∣ 1 + q ^ e := ⟨t + 1, by omega⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp this

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2.H3 := by
  intro n hn _ P Q
  have hprod := oma_prod_eq n hn
  have ha := oma_even n hn.2 hprod
  have h2m := oma_two_mem n ha
  have hledger := oma_two_ledger n hn.2 hprod
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hPe : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) = P := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hQe : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) = Q := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hsplit : ∀ f : ℕ → ℕ, ∑ p ∈ n.primeFactors.erase 2, f p = ∑ p ∈ P, f p + ∑ p ∈ Q, f p := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2) (fun p => n.factorization p = 1), hPe, hQe]
  have hsplitp : ∀ f : ℕ → ℕ, ∏ p ∈ n.primeFactors.erase 2, f p = (∏ p ∈ P, f p) * ∏ p ∈ Q, f p := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => n.factorization p = 1), hPe, hQe]
  have hPm : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1, h2, h3⟩
  have hQm : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones P, Finset.card_eq_sum_ones Q,
      ← hfd, hledger, hsplit]
    have hP : ∑ p ∈ P, ((if p % 8 = 7 then 1 else 0) + (if p % 4 = 3 then 1 else 0) + 1) ≤
        ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hPm p hp
      rw [h3, pow_one]
      have := oma_v2_lb p h1 h2
      omega
    have hQ : ∑ p ∈ Q, 1 ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun p hp => oma_v2_lb1 p _ (hQm p hp).1 (hQm p hp).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hP
    omega
  · have hself := oma_ppe n hn.2.ne'
    rw [← Finset.mul_prod_erase _ _ h2m, hsplitp] at hprod hself
    have hP1 : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [(hPm p hp).2.2, pow_one, add_comm]
    have hP2 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [(hPm p hp).2.2, pow_one]
    rw [hP1] at hprod
    rw [hP2] at hself
    have hQle : ∏ p ∈ Q, p ^ n.factorization p ≤ ∏ p ∈ Q, (1 + p ^ n.factorization p) :=
      Finset.prod_le_prod' fun p _ => by omega
    have hQpos : 0 < ∏ p ∈ Q, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (hQm p hp).1.pos _
    have hZpos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hPm p hp).1.pos
    set X := ∏ p ∈ P, (p + 1)
    set Z := ∏ p ∈ P, p
    set Y2 := ∏ p ∈ Q, (1 + p ^ n.factorization p)
    set W2 := ∏ p ∈ Q, p ^ n.factorization p
    set W1 := 2 ^ n.factorization 2
    by_contra hcon
    have hX : 2 * Z ≤ X := by omega
    have e1 : (1 + W1) * (X * Y2) = 2 * (W1 * (Z * W2)) := by rw [hprod, hself]
    have h3 : (1 + W1) * (2 * Z * W2) ≤ (1 + W1) * (X * Y2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hX hQle)
    have h4 : 0 < Z * W2 := Nat.mul_pos hZpos hQpos
    nlinarith
