import OMAStatements.S_oeis_a276116

open OMA.S_oeis_a276116 in
private lemma exists_avoiding_prime {m n p0 q0 p : ℕ}
    (hbez : m * q0 = n * p0 + 1) (heven : 2 ∣ m ∨ 2 ∣ n) (hp : p.Prime) :
    ∃ x : ℕ, ¬ p ∣ (m * x + p0) * (n * x + q0) := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases heven with hm2 | hn2
    · have hnp0_odd : ¬ 2 ∣ n * p0 := by
        intro h
        have h1 : 2 ∣ m * q0 := dvd_mul_of_dvd_left hm2 q0
        rw [hbez] at h1
        have h2 : 2 ∣ 1 := (Nat.dvd_add_right h).mp h1
        omega
      have hn_odd : ¬ 2 ∣ n := fun h => hnp0_odd (dvd_mul_of_dvd_left h p0)
      have hp0_odd : ¬ 2 ∣ p0 := fun h => hnp0_odd (dvd_mul_of_dvd_right h n)
      by_cases hq0 : 2 ∣ q0
      · refine ⟨1, ?_⟩
        rw [Nat.Prime.dvd_mul Nat.prime_two]
        push_neg
        constructor
        · intro h
          have : 2 ∣ p0 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hm2 1)).mp h
          exact hp0_odd this
        · intro h
          have : 2 ∣ n := by
            simpa using (Nat.dvd_add_left hq0).mp h
          exact hn_odd this
      · refine ⟨0, ?_⟩
        rw [Nat.Prime.dvd_mul Nat.prime_two]
        push Not
        simp only [mul_zero, zero_add]
        exact ⟨hp0_odd, hq0⟩
    · have hmq0_odd : ¬ 2 ∣ m * q0 := by
        intro h
        rw [hbez] at h
        have h2 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hn2 p0)).mp h
        omega
      have hm_odd : ¬ 2 ∣ m := fun h => hmq0_odd (dvd_mul_of_dvd_left h q0)
      have hq0_odd : ¬ 2 ∣ q0 := fun h => hmq0_odd (dvd_mul_of_dvd_right h m)
      by_cases hp0 : 2 ∣ p0
      · refine ⟨1, ?_⟩
        rw [Nat.Prime.dvd_mul Nat.prime_two]
        push_neg
        constructor
        · intro h
          have : 2 ∣ m := by
            simpa using (Nat.dvd_add_left hp0).mp h
          exact hm_odd this
        · intro h
          have : 2 ∣ q0 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hn2 1)).mp h
          exact hq0_odd this
      · refine ⟨0, ?_⟩
        rw [Nat.Prime.dvd_mul Nat.prime_two]
        push Not
        simp only [mul_zero, zero_add]
        exact ⟨hp0, hq0_odd⟩
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hno_two1 : ∀ x1 x2 : ℕ, x1 < x2 → x2 ≤ 2 →
        p ∣ m * x1 + p0 → p ∣ m * x2 + p0 → False := by
      intro x1 x2 hlt hle h1 h2
      have hdiff : p ∣ m * (x2 - x1) := by
        have heq : m * x2 + p0 = (m * x1 + p0) + m * (x2 - x1) := by
          zify [le_of_lt hlt]
          ring
        rw [heq] at h2
        exact (Nat.dvd_add_right h1).mp h2
      have hndvd : ¬ p ∣ (x2 - x1) := by
        intro h
        have hpos : 0 < x2 - x1 := by omega
        have hle' := Nat.le_of_dvd hpos h
        omega
      have hpm : p ∣ m := (hp.dvd_mul.mp hdiff).resolve_right hndvd
      have hpp0 : p ∣ p0 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpm x1)).mp h1
      have h1dvd : p ∣ 1 := by
        have hm' : p ∣ m * q0 := dvd_mul_of_dvd_left hpm q0
        rw [hbez] at hm'
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hpp0 n)).mp hm'
      exact hp.not_dvd_one h1dvd
    have hno_two2 : ∀ x1 x2 : ℕ, x1 < x2 → x2 ≤ 2 →
        p ∣ n * x1 + q0 → p ∣ n * x2 + q0 → False := by
      intro x1 x2 hlt hle h1 h2
      have hdiff : p ∣ n * (x2 - x1) := by
        have heq : n * x2 + q0 = (n * x1 + q0) + n * (x2 - x1) := by
          zify [le_of_lt hlt]
          ring
        rw [heq] at h2
        exact (Nat.dvd_add_right h1).mp h2
      have hndvd : ¬ p ∣ (x2 - x1) := by
        intro h
        have hpos : 0 < x2 - x1 := by omega
        have hle' := Nat.le_of_dvd hpos h
        omega
      have hpn : p ∣ n := (hp.dvd_mul.mp hdiff).resolve_right hndvd
      have hpq0 : p ∣ q0 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpn x1)).mp h1
      have h1dvd : p ∣ 1 := by
        have hm' : p ∣ m * q0 := dvd_mul_of_dvd_right hpq0 m
        rw [hbez] at hm'
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpn p0)).mp hm'
      exact hp.not_dvd_one h1dvd
    by_contra hall
    push_neg at hall
    have h0 := hp.dvd_mul.mp (hall 0)
    have h1 := hp.dvd_mul.mp (hall 1)
    have h2 := hp.dvd_mul.mp (hall 2)
    rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact hno_two1 0 1 (by omega) (by omega) h0a h1a
    · exact hno_two1 0 1 (by omega) (by omega) h0a h1a
    · exact hno_two1 0 2 (by omega) (by omega) h0a h2a
    · exact hno_two2 1 2 (by omega) (by omega) h1b h2b
    · exact hno_two1 1 2 (by omega) (by omega) h1a h2a
    · exact hno_two2 0 2 (by omega) (by omega) h0b h2b
    · exact hno_two2 0 1 (by omega) (by omega) h0b h1b
    · exact hno_two2 0 1 (by omega) (by omega) h0b h1b

open OMA.S_oeis_a276116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276116.main := by
  intro hdickson n hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨2, by omega, ?_⟩
    simp [ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  · have hn2 : 2 ≤ n := by omega
    set r := ArithmeticFunction.cardFactors n
    have hr_pos : 0 < r := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
    have hm_ex : ∃ m : ℕ, 0 < m ∧ ArithmeticFunction.cardFactors m = r ∧
        Nat.Coprime m n ∧ (2 ∣ m ∨ 2 ∣ n) := by
      by_cases hn2dvd : 2 ∣ n
      · obtain ⟨P, hPge, hPprime⟩ := Nat.exists_infinite_primes (n + 3)
        have hPndvd : ¬ P ∣ n := by
          intro h
          have := Nat.le_of_dvd (by omega) h
          omega
        have hcop : Nat.Coprime (P ^ r) n :=
          (hPprime.coprime_iff_not_dvd.mpr hPndvd).pow_left r
        refine ⟨P ^ r, pow_pos hPprime.pos r, ?_, hcop, Or.inr hn2dvd⟩
        exact ArithmeticFunction.cardFactors_apply_prime_pow hPprime
      · have hcop : Nat.Coprime (2 ^ r) n :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hn2dvd).pow_left r
        refine ⟨2 ^ r, pow_pos (by norm_num) r, ?_, hcop, Or.inl (dvd_pow_self 2 (by omega))⟩
        exact ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two
    obtain ⟨m, hm_pos, hm_cf, hcop, heven⟩ := hm_ex
    have hbez_ex : ∃ p0 q0 : ℕ, m * q0 = n * p0 + 1 := by
      have hgcd : (1 : ℤ) = (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n := by
        have := Nat.gcd_eq_gcd_ab m n
        rw [hcop.gcd_eq_one] at this
        simpa using this
      let K : ℤ := (m.gcdA n).natAbs + (m.gcdB n).natAbs + 1
      let qz : ℤ := m.gcdA n + (n : ℤ) * K
      let pz : ℤ := (m : ℤ) * K - m.gcdB n
      have hqz : 0 ≤ qz := by
        dsimp only [qz, K]
        have h1 : -((m.gcdA n).natAbs : ℤ) ≤ m.gcdA n := by omega
        have h2 : (1 : ℤ) ≤ (n : ℤ) := by omega
        have h3 : (0 : ℤ) ≤ ((m.gcdA n).natAbs : ℤ) + ((m.gcdB n).natAbs : ℤ) + 1 := by omega
        nlinarith
      have hpz : 0 ≤ pz := by
        dsimp only [pz, K]
        have h1 : m.gcdB n ≤ ((m.gcdB n).natAbs : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ (m : ℤ) := by omega
        have h3 : (0 : ℤ) ≤ ((m.gcdA n).natAbs : ℤ) + ((m.gcdB n).natAbs : ℤ) + 1 := by omega
        nlinarith
      refine ⟨pz.toNat, qz.toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hpz, Int.toNat_of_nonneg hqz]
      dsimp only [pz, qz]
      linarith
    obtain ⟨p0, q0, hbez⟩ := hbez_ex
    let a : Fin 2 → ℕ := fun i => if i = 0 then m else n
    let b : Fin 2 → ℕ := fun i => if i = 0 then p0 else q0
    have ha_pos : ∀ i : Fin 2, 0 < a i := by
      intro i
      fin_cases i <;> simpa [a]
    have hadm : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i : Fin 2, (a i * x + b i) := by
      intro p hp
      obtain ⟨x, hx⟩ := exists_avoiding_prime hbez heven hp
      refine ⟨x, ?_⟩
      simpa [Fin.prod_univ_two, a, b] using hx
    have hinf := hdickson 2 a b ha_pos hadm
    obtain ⟨x, hx⟩ := hinf.nonempty
    have hp_prime : (m * x + p0).Prime := by simpa [a, b] using hx 0
    have hq_prime : (n * x + q0).Prime := by simpa [a, b] using hx 1
    refine ⟨m * x + p0, hp_prime.one_le, ?_⟩
    have hmul_eq : (m * x + p0) * n + 1 = m * (n * x + q0) := by
      calc (m * x + p0) * n + 1 = m * n * x + (n * p0 + 1) := by ring
        _ = m * n * x + m * q0 := by rw [← hbez]
        _ = m * (n * x + q0) := by ring
    rw [hmul_eq]
    rw [ArithmeticFunction.cardFactors_mul hp_prime.ne_zero (by omega)]
    rw [ArithmeticFunction.cardFactors_mul (by omega) hq_prime.ne_zero]
    rw [ArithmeticFunction.cardFactors_apply_prime hp_prime,
        ArithmeticFunction.cardFactors_apply_prime hq_prime, hm_cf]
    ring
