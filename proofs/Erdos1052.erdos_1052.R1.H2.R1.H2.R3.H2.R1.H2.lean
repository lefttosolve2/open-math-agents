import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro n hn ha S hS
  intro P
  set a := padicValNat 2 n with ha_def
  intro hbal
  rw [show (1 + 2 ^ a) = (2 ^ a + 1) from by omega] at hbal
  have hnpos : 0 < n := hn.2
  have hnne : n ≠ 0 := by omega
  have ha4 : 4 ≤ a := ha_def ▸ ha
  -- 2 divides n
  have h2pow : 2 ^ a ∣ n := pow_padicValNat_dvd
  have h2divn : 2 ∣ n := by
    have : 2 ^ 1 ∣ 2 ^ a := pow_dvd_pow 2 (by omega : 1 ≤ a)
    exact dvd_trans this h2pow
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2divn, hnne⟩
  have ha_eq_factor : a = n.factorization 2 := Nat.factorization_def n Nat.prime_two
  -- erase2 = S ∪ P (disjoint)
  have herase : n.primeFactors.erase 2 = S ∪ P := by
    ext p
    constructor
    · intro hp
      have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hppf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
      have pprime : p.Prime := Nat.prime_of_mem_primeFactors hppf
      by_cases hsq : p ^ 2 ∣ n
      · exact Finset.mem_union.mpr (Or.inl ((hS p).mpr ⟨pprime, hpne2, hsq⟩))
      · have hmemP : p ∈ P := by
          refine Finset.mem_filter.mpr ⟨hppf, ?_⟩
          refine ⟨hpne2, ?_⟩
          have hpdiv : p ∣ n := Nat.dvd_of_mem_primeFactors hppf
          have he1 : 1 ≤ n.factorization p := (pprime.dvd_iff_one_le_factorization hnne).mp hpdiv
          have he2 : n.factorization p < 2 := by
            by_contra h
            push Not at h
            have : p ^ 2 ∣ n := (pprime.pow_dvd_iff_le_factorization hnne).mpr h
            exact hsq this
          omega
        exact Finset.mem_union.mpr (Or.inr hmemP)
    · intro hp
      rw [Finset.mem_union] at hp
      rcases hp with (hs | hpP)
      · have h := (hS p).mp hs
        have pprime : p.Prime := h.1
        have hpne2 : p ≠ 2 := h.2.1
        have hsq : p ^ 2 ∣ n := h.2.2
        have hpdiv : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
        have : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pprime, hpdiv, hnne⟩
        exact Finset.mem_erase.mpr ⟨hpne2, this⟩
      · have hpP' := Finset.mem_filter.mp hpP
        exact Finset.mem_erase.mpr ⟨hpP'.2.1, hpP'.1⟩
  have hdisjoint : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    have pprime : p.Prime := ((hS p).mp hpS).1
    have hsq : p ^ 2 ∣ n := ((hS p).mp hpS).2.2
    have hpP' := Finset.mem_filter.mp hpP
    have : ¬ p ^ 2 ∣ n := by
      intro hsq2
      have : 2 ≤ n.factorization p := (pprime.pow_dvd_iff_le_factorization hnne).mp hsq2
      have heq : n.factorization p = 1 := hpP'.2.2
      omega
    exact this hsq
  have hprod_erase : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    rw [herase]
    rw [Finset.prod_union hdisjoint]
    have : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [hp'.2.2]
      simp
    rw [this]
  -- n / 2^a = product over erased primes
  have hmul : 2 ^ a * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) = n := by
    have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hnne
    have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = (2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    rw [← ha_eq_factor] at h2
    calc 2 ^ a * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := h2.symm
        _ = n := h1.symm
  have hoddpart : n / 2 ^ a = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left (by positivity) (hmul.symm.trans (mul_comm (2 ^ a) _))
  have hx : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a := by
    rw [← hprod_erase, hoddpart]
  -- First conclusion: 2^a+1 | n/2^a
  have hdiv1 : (2 ^ a + 1) ∣ 2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    have heq : 2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) =
        (2 ^ a + 1) * ((∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p))) :=
      hbal.symm.trans (mul_assoc (2 ^ a + 1) (∏ q ∈ S, (1 + q ^ n.factorization q)) (∏ p ∈ P, (1 + p)))
    rw [heq]
    apply dvd_mul_right
  have hnotdiv2 : ¬ 2 ∣ (2 ^ a + 1) := by
    intro h
    have h2pow1 : 2 ∣ 2 ^ a := by
      have : 2 ^ 1 ∣ 2 ^ a := pow_dvd_pow 2 (by omega : 1 ≤ a)
      exact this
    have hd := Nat.dvd_sub h h2pow1
    have : 2 ∣ 1 := by rwa [show (2 ^ a + 1) - 2 ^ a = 1 from by omega] at hd
    have : 2 = 1 := (Nat.dvd_one).mp this
    omega
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hnotdiv2
  have hfirst : (2 ^ a + 1) ∣ n / 2 ^ a := by
    have hdiv2 : (2 ^ a + 1) ∣ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
      have heq : (2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q)) * (∏ p ∈ P, p) =
                 2 ^ (a + 1) * ((∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)) := mul_assoc _ _ _
      have hdiv1' := hdiv1
      rw [heq] at hdiv1'
      exact (hcop.dvd_mul_left (m := 2 ^ (a + 1)) (n := (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p))).mp hdiv1'
    rwa [hx] at hdiv2
  -- Second conclusion
  have hsecond : ∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
    intro q hqS
    have qprime : q.Prime := ((hS q).mp hqS).1
    have hsq_q : q ^ 2 ∣ n := ((hS q).mp hqS).2.2
    have hqdivn : q ∣ n := dvd_trans (dvd_pow_self q (by decide)) hsq_q
    have he_pos : 1 ≤ n.factorization q := (qprime.dvd_iff_one_le_factorization hnne).mp hqdivn
    -- split products
    have hA_split : ∏ r ∈ S, (1 + r ^ n.factorization r) = (1 + q ^ n.factorization q) * ∏ r ∈ S.erase q, (1 + r ^ n.factorization r) :=
      (Finset.mul_prod_erase S (fun r => 1 + r ^ n.factorization r) hqS).symm
    have hC_split : ∏ r ∈ S, r ^ n.factorization r = q ^ n.factorization q * ∏ r ∈ S.erase q, r ^ n.factorization r :=
      (Finset.mul_prod_erase S (fun r => r ^ n.factorization r) hqS).symm
    have heq_q : (2 ^ a + 1) * (1 + q ^ n.factorization q) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) =
        2 ^ (a + 1) * q ^ n.factorization q * (∏ r ∈ S.erase q, r ^ n.factorization r) * (∏ p ∈ P, p) := by
      have heq := hbal
      rw [hA_split, hC_split] at heq
      rw [← mul_assoc (2 ^ a + 1) (1 + q ^ n.factorization q) (∏ r ∈ S.erase q, (1 + r ^ n.factorization r))] at heq
      rw [← mul_assoc (2 ^ (a + 1)) (q ^ n.factorization q) (∏ r ∈ S.erase q, r ^ n.factorization r)] at heq
      exact heq
    have hqdiv : q ^ n.factorization q ∣ (2 ^ a + 1) * (1 + q ^ n.factorization q) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
      rw [heq_q]
      have : 2 ^ (a + 1) * q ^ n.factorization q * (∏ r ∈ S.erase q, r ^ n.factorization r) * (∏ p ∈ P, p) =
             q ^ n.factorization q * (2 ^ (a + 1) * (∏ r ∈ S.erase q, r ^ n.factorization r) * (∏ p ∈ P, p)) := by ring
      rw [this]
      exact dvd_mul_right _ _
    -- coprime q^e with 1+q^e
    have hqcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      have hnotdiv : ¬ q ∣ (1 + q ^ n.factorization q) := by
        intro h
        have hqpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega : n.factorization q ≠ 0)
        have hd := Nat.dvd_sub h hqpow
        have : q ∣ 1 := by rwa [show (1 + q ^ n.factorization q) - q ^ n.factorization q = 1 from by omega] at hd
        have : q = 1 := (Nat.dvd_one).mp this
        exact qprime.ne_one this
      exact (Nat.Prime.coprime_pow_of_not_dvd qprime hnotdiv).symm
    have hqdiv2 : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) * ((2 ^ a + 1) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) := by
      have := hqdiv
      rwa [show (2 ^ a + 1) * (1 + q ^ n.factorization q) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) =
            (1 + q ^ n.factorization q) * ((2 ^ a + 1) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) by ring] at this
    have hqfinal : q ^ n.factorization q ∣ (2 ^ a + 1) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) :=
      (hqcop.dvd_mul_left).mp hqdiv2
    have hqfinal' : q ^ n.factorization q ∣ (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
      rw [show (2 ^ a + 1) = (1 + 2 ^ a) from by omega] at hqfinal
      exact hqfinal
    exact hqfinal'
  exact ⟨hfirst, hsecond⟩
