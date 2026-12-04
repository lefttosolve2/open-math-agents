import OMAReductions.R_arxiv_1801_04770_R1


private lemma q1 (y : ℕ) : y ^ 2 % 4 ≠ 3 := by
  have h : y % 4 < 4 := Nat.mod_lt y (by decide)
  have z7 : y = 4 * (y / 4) + y % 4 := (Nat.div_add_mod y 4).symm
  have z9 : y ^ 2 = 4 * (4 * (y / 4) ^ 2 + 2 * (y / 4) * (y % 4)) + (y % 4) ^ 2 := by
    conv_lhs => rw [z7]
    ring
  rw [z9, Nat.mul_add_mod]
  generalize y % 4 = r at h ⊢
  interval_cases r <;> decide

private lemma q2 {A : ℕ} (hA : A ≠ 0)
    (heven_odd : ∀ q : ℕ, q.Prime → q ≠ 2 → Even (A.factorization q)) :
    (∃ y : ℕ, A = y ^ 2) ∨ (∃ y : ℕ, A = 2 * y ^ 2) := by
  let y := ∏ p ∈ A.primeFactors, p ^ (A.factorization p / 2)
  have z3 : y ^ 2 = ∏ p ∈ A.primeFactors, p ^ (2 * (A.factorization p / 2)) := by
    simp only [y, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have z2 : ∏ p ∈ A.primeFactors, p ^ A.factorization p = A :=
    Nat.factorization_prod_pow_eq_self hA
  rcases Nat.even_or_odd (A.factorization 2) with z8 | z6
  · left
    refine ⟨y, ?_⟩
    rw [z3]
    conv_lhs => rw [← z2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have z4 : Even (A.factorization p) := by
      by_cases z1 : p = 2
      · subst z1; exact z8
      · exact heven_odd p (Nat.prime_of_mem_primeFactors hp) z1
    obtain ⟨t, ht⟩ := z4
    rw [ht, show 2 * ((t + t) / 2) = t + t by omega]
  · right
    refine ⟨y, ?_⟩
    have z0 : 2 ∈ A.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_two, ?_, hA⟩
      have z10 : A.factorization 2 ≠ 0 := by obtain ⟨t, ht⟩ := z6; omega
      exact Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hA |>.mpr (by omega)
    rw [z3]
    conv_lhs => rw [← z2]
    rw [← Finset.mul_prod_erase A.primeFactors _ z0,
      ← Finset.mul_prod_erase A.primeFactors _ z0, ← mul_assoc]
    congr 1
    · obtain ⟨t, ht⟩ := z6
      rw [ht, show 2 * ((2 * t + 1) / 2) = 2 * t by omega, ← pow_succ']
    · refine Finset.prod_congr rfl fun p hp => ?_
      have z1 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have z5 : p ∈ A.primeFactors := (Finset.mem_erase.mp hp).2
      have z4 : Even (A.factorization p) := heven_odd p (Nat.prime_of_mem_primeFactors z5) z1
      obtain ⟨t, ht⟩ := z4
      rw [ht, show 2 * ((t + t) / 2) = t + t by omega]


theorem OMA.solution : OMA.R_arxiv_1801_04770_R1.H1 := by
  intro a b n x ha z18 hn z5 z20
  obtain ⟨k, rfl⟩ := z5
  have hk : 4 ≤ k := by omega
  have z17 : 3 ≤ a := by omega
  have z19 : 81 ≤ a ^ k := by
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      _ ≤ a ^ k := Nat.pow_le_pow_left z17 k
  have z28 : 81 ≤ b ^ k := by
    calc 81 ≤ a ^ k := z19
      _ ≤ b ^ k := Nat.pow_le_pow_left z18.le k
  have z0 : a ^ (k + k) = (a ^ k) ^ 2 := by rw [pow_add, sq]
  have z4 : b ^ (k + k) = (b ^ k) ^ 2 := by rw [pow_add, sq]
  have z26 : 4 ≤ a ^ (k + k) := by rw [z0]; nlinarith
  have z27 : 4 ≤ b ^ (k + k) := by rw [z4]; nlinarith
  set A := a ^ (k + k) - 2
  set B := b ^ (k + k) - 2
  have z7 : A ≠ 0 := by omega
  have z15 : B ≠ 0 := by omega
  have z13 : A * B = x ^ 2 := by
    have hz : ((A * B : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by
      have z14 : (A : ℤ) = (a : ℤ) ^ (k + k) - 2 := by
        simp only [A]
        rw [Nat.cast_sub (by omega)]
        push_cast; rfl
      have z16 : (B : ℤ) = (b : ℤ) ^ (k + k) - 2 := by
        simp only [B]
        rw [Nat.cast_sub (by omega)]
        push_cast; rfl
      rw [Nat.cast_mul, z14, z16, Nat.cast_pow]
      exact z20
    exact Int.ofNat.inj hz
  have z3 : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd (A.factorization q) := by
    by_contra hno
    push_neg at hno
    have z1 : ∀ q : ℕ, q.Prime → q ≠ 2 → Even (A.factorization q) := by
      intro q hq hq2
      exact Nat.not_odd_iff_even.mp (hno q hq hq2)
    rcases q2 z7 z1 with ⟨y, hy⟩ | ⟨y, hy⟩
    · have z23 : y < a ^ k := by
        have : y ^ 2 < (a ^ k) ^ 2 := by
          rw [← hy]; simp only [A, z0]; omega
        nlinarith
      have z6 : y ≤ a ^ k - 1 := by omega
      have z21 : y ^ 2 ≤ (a ^ k - 1) ^ 2 := Nat.pow_le_pow_left z6 2
      have z25 : (a ^ k - 1) ^ 2 + 2 < (a ^ k) ^ 2 := by
        obtain ⟨t, ht⟩ : ∃ t, a ^ k = t + 81 := ⟨a ^ k - 81, by omega⟩
        rw [ht]
        simp only [show t + 81 - 1 = t + 80 by omega]
        nlinarith
      have : A + 2 = (a ^ k) ^ 2 := by simp only [A, z0]; omega
      omega
    · have z11 : 2 ∣ A := ⟨y ^ 2, hy⟩
      have z2 : 2 ∣ a ^ (k + k) := by
        have z8 : a ^ (k + k) = A + 2 := by omega
        rw [z8]
        exact Nat.dvd_add z11 dvd_rfl
      have z12 : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two z2
      obtain ⟨c, rfl⟩ := z12
      have h8 : 8 ∣ (2 * c) ^ (k + k) := by
        rw [mul_pow]
        have z10 : 8 ∣ 2 ^ (k + k) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          exact Nat.pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_left z10 _
      obtain ⟨t, ht⟩ := h8
      have z29 : 1 ≤ t := by omega
      have z22 : y ^ 2 = 4 * t - 1 := by omega
      have z9 : y ^ 2 % 4 = 3 := by
        rw [z22]
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        rw [show 4 * (u + 1) - 1 = 4 * u + 3 by omega, Nat.mul_add_mod]
      exact q1 y z9
  obtain ⟨q, hq, hq2, hoddA⟩ := z3
  refine ⟨q, hq, hq2, hoddA, ?_⟩
  have z24 : A.factorization q + B.factorization q = 2 * x.factorization q := by
    have h1 := congrArg (fun m => m.factorization q) z13
    rw [Nat.factorization_mul z7 z15, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  rw [Nat.odd_iff] at hoddA ⊢
  omega
