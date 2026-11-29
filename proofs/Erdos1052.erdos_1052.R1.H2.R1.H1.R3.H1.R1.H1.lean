import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1
-- Credit: @HomelessNoodles

/-
Let O be the odd prime factors of n, S those with exponent at least 2 and P those with exponent 1,
so O is the disjoint union of S and P.
* n is even: otherwise every prime factor is odd, there is at most one (at most v2 n + 1 odd prime
  factors), each factor 1 + p ^ (-e) is at most 4/3, and the product of these factors, which is 2
  by the balance equation, would be below 2.
* The balance equation (product of 1 + p ^ e over the prime powers exactly dividing n equals 2 n)
  and n = product of the p ^ e both split at 2 and then over S and P (where e = 1).
* S.card + P.card is the number of odd prime factors, at most v2 n + 1.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H1 := by
  intro n hn S hS
  dsimp only
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  -- evenness, via the abundancy product
  set f : ℕ → ℚ := fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹ with hf
  have hfull : ∏ p ∈ n.primeFactors, f p = 2 := by
    have h1 := congrArg (Nat.cast (R := ℚ)) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    have h2 := congrArg (Nat.cast (R := ℚ)) (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0)
    push_cast at h1 h2
    have hterm : ∀ p ∈ n.primeFactors,
        f p = (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
      intro p hp
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      simp only [hf]
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, h1, h2]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  have hf0 : ∀ p, 0 ≤ f p := fun p => by positivity
  have he1 : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have ha : 1 ≤ padicValNat 2 n := by
    by_contra hlt
    have h0 : padicValNat 2 n = 0 := by omega
    have h2n : 2 ∉ n.primeFactors := by
      intro h2
      have h2d : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := one_le_padicValNat_of_dvd hn0 h2d
      omega
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp hp2
      exact h2n (hp2 ▸ hp)
    rw [hfilt, h0] at hcard
    have hle : ∀ p ∈ n.primeFactors, f p ≤ 4 / 3 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp3 : 3 ≤ p := by
        have := hpp.two_le
        have : p ≠ 2 := fun h => h2n (h ▸ hp)
        omega
      have hpe : (3 : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
        calc (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ n.factorization p :=
            pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) (he1 p hp)
      have hinv : ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 1 / 3 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num
        linarith
      simp only [hf]
      linarith
    have hprod : ∏ p ∈ n.primeFactors, f p ≤ (4 / 3 : ℚ) ^ n.primeFactors.card := by
      calc ∏ p ∈ n.primeFactors, f p ≤ ∏ p ∈ n.primeFactors, (4 / 3 : ℚ) :=
            Finset.prod_le_prod (fun p _ => hf0 p) hle
        _ = (4 / 3 : ℚ) ^ n.primeFactors.card := Finset.prod_const _
    have hpow : (4 / 3 : ℚ) ^ n.primeFactors.card ≤ (4 / 3 : ℚ) ^ 1 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hfull] at hprod
    norm_num at hpow
    linarith
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans pow_padicValNat_dvd
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  -- the split into S and P
  set O := n.primeFactors.erase 2 with hO
  have hSeq : S = O.filter (fun p => 2 ≤ n.factorization p) := by
    ext p
    rw [hS p, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hp2, hsq⟩
      exact ⟨⟨hp2, hp, (dvd_pow_self p two_ne_zero).trans hsq, hn0⟩,
        (hp.pow_dvd_iff_le_factorization hn0).mp hsq⟩
    · rintro ⟨⟨hp2, hp, -, -⟩, he⟩
      exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩
  have hPeq : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) =
      O.filter (fun p => ¬ 2 ≤ n.factorization p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, hO]
    constructor
    · rintro ⟨hp, hp2, he⟩
      exact ⟨⟨hp2, hp⟩, by omega⟩
    · rintro ⟨⟨hp2, hp⟩, he⟩
      have := he1 p hp
      exact ⟨hp, hp2, by omega⟩
  rw [hPeq, hSeq]
  have hPone : ∀ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpO, he⟩ := Finset.mem_filter.mp hp
    have := he1 p (Finset.mem_of_mem_erase hpO)
    omega
  refine ⟨ha, ?_, ?_⟩
  · have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase _ _ h2mem, hfac2,
      ← Finset.prod_filter_mul_prod_filter_not O (fun p => 2 ≤ n.factorization p)] at hbal hself
    have hA : ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), (1 + p ^ n.factorization p) =
        ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), (1 + p) :=
      Finset.prod_congr rfl (fun p hp => by rw [hPone p hp, pow_one])
    have hB : ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), p ^ n.factorization p =
        ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), p :=
      Finset.prod_congr rfl (fun p hp => by rw [hPone p hp, pow_one])
    rw [hA] at hbal
    rw [hB] at hself
    set A := ∏ q ∈ O.filter (fun p => 2 ≤ n.factorization p), (1 + q ^ n.factorization q) with hAd
    set B := ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), (1 + p) with hBd
    set C := ∏ q ∈ O.filter (fun p => 2 ≤ n.factorization p), q ^ n.factorization q with hCd
    set D := ∏ p ∈ O.filter (fun p => ¬ 2 ≤ n.factorization p), p with hDd
    calc (1 + 2 ^ padicValNat 2 n) * A * B = (1 + 2 ^ padicValNat 2 n) * (A * B) := by ring
      _ = 2 * n := hbal
      _ = 2 * (2 ^ padicValNat 2 n * (C * D)) := by rw [hself]
      _ = 2 ^ (padicValNat 2 n + 1) * C * D := by ring
  · rw [Finset.card_filter_add_card_filter_not]
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [Finset.filter_ne'] at hcard
    exact hcard
