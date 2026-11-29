import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3
-- Credit: @HomelessNoodles
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     1 ≤ padicValNat 2 n ∧     ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *       (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧     (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-
Dividing the balance equation (product of 1 + p ^ e over the prime powers exactly dividing n equals
2 n) by the product of the p ^ e (which is n) gives that the product of 1 + p ^ (-e) is 2.
n is even: otherwise every prime factor is odd, there is at most one of them (at most v2 n + 1 odd
prime factors), and each factor 1 + p ^ (-e) is at most 4/3, so the product is below 2.
Splitting off the factor at 2 gives the identity; since that factor is at most 3/2, the odd part
is at least 2 / (3/2) = 4/3.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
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
  -- n is even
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
      have he : 1 ≤ n.factorization p := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
        omega
      have hpe : (3 : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
        calc (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ n.factorization p :=
            pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) he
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
  have hf2 : f 2 = 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by
    simp only [hf, Nat.factorization_def n Nat.prime_two]
    norm_num
  have hid : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, f p) = 2 := by
    have h := hfull
    rw [← Finset.mul_prod_erase _ _ h2mem, hf2] at h
    exact h
  refine ⟨ha, hid, ?_⟩
  set P := ∏ p ∈ n.primeFactors.erase 2, f p with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => hf0 p)
  have hx0 : (0 : ℚ) ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hx : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at h2 ⊢
    linarith
  nlinarith [hid, hx, hx0, hP0, mul_le_mul_of_nonneg_right hx hP0]
