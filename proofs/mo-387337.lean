import OMAStatements.S_mo_387337

namespace OMA.S_mo_387337

-- ============================================================================
-- Section 1: Elementary Number Theory & Binomial Coefficients mod p
-- ============================================================================

private def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

private lemma sumTo_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumTo]
    rw [ih]
    omega

private lemma sumTo_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) :
    sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma sumTo_succ_shift (n : Nat) (f : Nat → Nat) :
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => dsimp only [sumTo]; omega
  | succ k ih =>
    change sumTo (k + 1) f + f (k + 1) = f 0 + (sumTo k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]
    omega

private lemma sumTo_mod (p n : Nat) (f : Nat → Nat) :
    sumTo n f % p = sumTo n (fun i => f i % p) % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumTo]
    rw [Nat.add_mod, ih, Nat.mod_add_mod]

private lemma sumTo_mod_zero (p n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i % p = 0) :
    sumTo n f % p = 0 := by
  rw [sumTo_mod, sumTo_zero n (fun i => f i % p) h, Nat.zero_mod]

private lemma chooseNat_zero_right (n : Nat) : chooseNat n 0 = 1 := by
  cases n <;> rfl

private lemma chooseNat_eq_zero_of_lt (n k : Nat) (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      dsimp only [chooseNat]
      rw [ih j (by omega), ih (j + 1) (by omega)]

private lemma chooseNat_self (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [chooseNat]
    rw [ih, chooseNat_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]

private lemma chooseNat_one_right (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [chooseNat]
    rw [chooseNat_zero_right, ih]
    omega

private lemma chooseNat_mul_succ (n k : Nat) :
    (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j =>
      change (j + 2) * (chooseNat 0 (j + 1) + chooseNat 0 (j + 2)) = 1 * chooseNat 0 (j + 1)
      rw [chooseNat_eq_zero_of_lt 0 (j + 1) (by omega),
          chooseNat_eq_zero_of_lt 0 (j + 2) (by omega)]
      simp
  | succ m ih =>
    change (k + 1) * (chooseNat (m + 1) k + chooseNat (m + 1) (k + 1)) = (m + 2) * chooseNat (m + 1) k
    rw [Nat.mul_add, ih k]
    cases k with
    | zero =>
      rw [chooseNat_zero_right, chooseNat_zero_right]
      omega
    | succ j =>
      have h1 : (j + 2) * chooseNat (m + 1) (j + 1) =
          (j + 1) * chooseNat (m + 1) (j + 1) + chooseNat (m + 1) (j + 1) :=
        Nat.succ_mul (j + 1) (chooseNat (m + 1) (j + 1))
      rw [h1, ih j]
      have h2 : chooseNat (m + 1) (j + 1) = chooseNat m j + chooseNat m (j + 1) := rfl
      calc (m + 1) * chooseNat m j + chooseNat (m + 1) (j + 1) + (m + 1) * chooseNat m (j + 1)
          = (m + 1) * (chooseNat m j + chooseNat m (j + 1)) + chooseNat (m + 1) (j + 1) := by
            rw [Nat.mul_add]; omega
        _ = (m + 1) * chooseNat (m + 1) (j + 1) + chooseNat (m + 1) (j + 1) := by rw [← h2]
        _ = (m + 2) * chooseNat (m + 1) (j + 1) := (Nat.succ_mul (m + 1) _).symm

private lemma prime_dvd_chooseNat_prime (p k : Nat) (hp : IsPrimeNat p)
    (hk0 : 0 < k) (hkp : k < p) : p ∣ chooseNat p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul := chooseNat_mul_succ p' k'
  have hdvd : (p' + 1) ∣ (k' + 1) * chooseNat (p' + 1) (k' + 1) := ⟨chooseNat p' k', hmul⟩
  rcases hp.2 (k' + 1) (chooseNat (p' + 1) (k' + 1)) hdvd with h1 | h2
  · rcases h1 with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : (p' + 1) * (q' + 1) ≥ p' + 1 := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · exact h2

/-- Vandermonde's identity for chooseNat. -/
private lemma vandermonde (a b n : Nat) :
    chooseNat (a + b) n = sumTo (n + 1) (fun i => chooseNat a i * chooseNat b (n - i)) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.zero_add, sumTo_succ_shift]
    have hrest : sumTo n (fun i => chooseNat 0 (i + 1) * chooseNat b (n - (i + 1))) = 0 := by
      apply sumTo_zero
      intro i _
      rw [chooseNat_eq_zero_of_lt 0 (i + 1) (by omega), Nat.zero_mul]
    rw [hrest, Nat.add_zero, Nat.sub_zero]
    change chooseNat b n = 1 * chooseNat b n
    rw [Nat.one_mul]
  | succ a' ih =>
    cases n with
    | zero =>
      dsimp only [sumTo]
      rw [chooseNat_zero_right, chooseNat_zero_right, chooseNat_zero_right]
    | succ m =>
      have hstep : a' + 1 + b = (a' + b) + 1 := by omega
      rw [hstep]
      dsimp only [chooseNat]
      rw [ih m, ih (m + 1)]
      rw [sumTo_succ_shift (m + 1) (fun i => chooseNat (a' + 1) i * chooseNat b (m + 1 - i))]
      rw [sumTo_succ_shift (m + 1) (fun i => chooseNat a' i * chooseNat b (m + 1 - i))]
      have h0 : chooseNat (a' + 1) 0 * chooseNat b (m + 1 - 0) =
          chooseNat a' 0 * chooseNat b (m + 1 - 0) := by
        rw [chooseNat_zero_right, chooseNat_zero_right]
      rw [h0]
      have hcomb : sumTo (m + 1) (fun i => chooseNat (a' + 1) (i + 1) * chooseNat b (m + 1 - (i + 1))) =
          sumTo (m + 1) (fun i => chooseNat a' i * chooseNat b (m - i)) +
          sumTo (m + 1) (fun i => chooseNat a' (i + 1) * chooseNat b (m + 1 - (i + 1))) := by
        rw [← sumTo_add]
        apply sumTo_congr
        intro i _
        have hsub : m + 1 - (i + 1) = m - i := by omega
        rw [hsub]
        change (chooseNat a' i + chooseNat a' (i + 1)) * chooseNat b (m - i) = _
        rw [Nat.add_mul]
      rw [hcomb]
      omega

private lemma vandermonde_mod_prime_step (p b n : Nat) (hp : IsPrimeNat p) :
    chooseNat (p + b) n % p =
      (chooseNat b n + if p ≤ n then chooseNat b (n - p) else 0) % p := by
  rw [vandermonde p b n]
  have hp2 := hp.1
  by_cases hpn : p ≤ n
  · rw [if_pos hpn]
    have hsplit : ∀ m, m ≥ p →
        sumTo (m + 1) (fun i => chooseNat p i * chooseNat b (n - i)) % p =
        (chooseNat b n + chooseNat b (n - p)) % p := by
      intro m hm
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hmp : m' + 1 = p
        · subst hmp
          change (sumTo (m' + 1) (fun i => chooseNat (m' + 1) i * chooseNat b (n - i)) +
                  chooseNat (m' + 1) (m' + 1) * chooseNat b (n - (m' + 1))) % (m' + 1) =
                 (chooseNat b n + chooseNat b (n - (m' + 1))) % (m' + 1)
          rw [chooseNat_self, Nat.one_mul]
          rw [sumTo_succ_shift]
          have hmid2 : sumTo m' (fun i => chooseNat (m' + 1) (i + 1) * chooseNat b (n - (i + 1))) % (m' + 1) = 0 := by
            apply sumTo_mod_zero
            intro i hi
            have hdvd := prime_dvd_chooseNat_prime (m' + 1) (i + 1) hp (by omega) (by omega)
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
          have h0 : chooseNat (m' + 1) 0 * chooseNat b (n - 0) = chooseNat b n := by
            rw [Nat.sub_zero, chooseNat_zero_right, Nat.one_mul]
          rw [h0, Nat.add_mod, Nat.add_mod (chooseNat b n), hmid2, Nat.add_zero, Nat.mod_mod, ← Nat.add_mod]
        · have hm' : m' ≥ p := by omega
          dsimp only [sumTo]
          rw [chooseNat_eq_zero_of_lt p (m' + 1) (by omega), Nat.zero_mul, Nat.add_zero]
          exact ih hm'
    exact hsplit n hpn
  · rw [if_neg hpn, Nat.add_zero]
    rw [sumTo_succ_shift]
    have h0 : chooseNat p 0 * chooseNat b (n - 0) = chooseNat b n := by
      rw [Nat.sub_zero, chooseNat_zero_right, Nat.one_mul]
    have hmid : sumTo n (fun i => chooseNat p (i + 1) * chooseNat b (n - (i + 1))) % p = 0 := by
      apply sumTo_mod_zero
      intro i hi
      have hdvd := prime_dvd_chooseNat_prime p (i + 1) hp (by omega) (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
    rw [h0, Nat.add_mod, hmid, Nat.add_zero, Nat.mod_mod, Nat.add_zero]

/-- Lucas's theorem for multiples of a prime p:
    C(p*a, p*j) = C(a, j) (mod p), and C(p*a, n) = 0 (mod p) when p does not divide n. -/
private lemma chooseNat_mul_prime_mod (p : Nat) (hp : IsPrimeNat p) :
    ∀ a n : Nat,
      (∀ j, n = p * j → chooseNat (p * a) n % p = chooseNat a j % p) ∧
      (¬ (p ∣ n) → chooseNat (p * a) n % p = 0) := by
  intro a
  have hp2 := hp.1
  induction a with
  | zero =>
    intro n
    constructor
    · intro j hj
      cases j with
      | zero => rw [hj, Nat.mul_zero]
      | succ j' =>
        have hpos : 0 < p * (j' + 1) := Nat.mul_pos (by omega) (by omega)
        rw [Nat.mul_zero, hj, chooseNat_eq_zero_of_lt 0 (p * (j' + 1)) hpos,
            chooseNat_eq_zero_of_lt 0 (j' + 1) (by omega)]
    · intro hndvd
      cases n with
      | zero => exact False.elim (hndvd ⟨0, by simp⟩)
      | succ n' => rw [Nat.mul_zero, chooseNat_eq_zero_of_lt 0 (n' + 1) (by omega), Nat.zero_mod]
  | succ a' ih =>
    intro n
    have hpa : p * (a' + 1) = p + p * a' := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hpa, vandermonde_mod_prime_step p (p * a') n hp]
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [hj, Nat.mul_zero]
        have hlt : ¬ (p ≤ 0) := by omega
        rw [if_neg hlt, Nat.add_zero, chooseNat_zero_right, chooseNat_zero_right]
      | succ j' =>
        have hpn : p ≤ n := by rw [hj]; exact Nat.le_mul_of_pos_right p (by omega)
        rw [if_pos hpn]
        have hsub : n - p = p * j' := by
          rw [hj, Nat.mul_add, Nat.mul_one]; omega
        rw [hsub, Nat.add_mod, (ih n).1 (j' + 1) hj, (ih (p * j')).1 j' rfl, ← Nat.add_mod]
        dsimp only [chooseNat]
        rw [Nat.add_comm]
    · intro hndvd
      by_cases hpn : p ≤ n
      · rw [if_pos hpn]
        have hndvd' : ¬ (p ∣ (n - p)) := by
          intro ⟨q, hq⟩
          apply hndvd
          exact ⟨q + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
        rw [Nat.add_mod, (ih n).2 hndvd, (ih (n - p)).2 hndvd', Nat.add_zero, Nat.zero_mod]
      · rw [if_neg hpn, Nat.add_zero]
        exact (ih n).2 hndvd

private lemma prime_dvd_chooseNat_prime_pow (p : Nat) (hp : IsPrimeNat p) :
    ∀ k m : Nat, 0 < m → m < p ^ k → p ∣ chooseNat (p ^ k) m := by
  intro k
  have hp2 := hp.1
  induction k with
  | zero => intro m hm0 hm1; simp at hm1; omega
  | succ k' ih =>
    intro m hm0 hm1
    have hpow : p ^ (k' + 1) = p * p ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨j, rfl⟩
      have hj0 : 0 < j := by
        cases j with
        | zero => simp at hm0
        | succ _ => omega
      have hjk : j < p ^ k' := by
        rw [hpow] at hm1
        exact Nat.lt_of_mul_lt_mul_left hm1
      have hmod := (chooseNat_mul_prime_mod p hp (p ^ k') (p * j)).1 j rfl
      have hih := ih j hj0 hjk
      have hih_mod : chooseNat (p ^ k') j % p = 0 := Nat.mod_eq_zero_of_dvd hih
      rw [hih_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    · exact Nat.dvd_of_mod_eq_zero ((chooseNat_mul_prime_mod p hp (p ^ k') m).2 hdvd)

private lemma chooseNat_prime_pow_mul_mod (p : Nat) (hp : IsPrimeNat p) (m : Nat) :
    ∀ k : Nat, chooseNat (p ^ k * m) (p ^ k) % p = m % p := by
  intro k
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, chooseNat_one_right]
  | succ k' ih =>
    have h1 : p ^ (k' + 1) * m = p * (p ^ k' * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k') p, Nat.mul_assoc]
    have h2 : p ^ (k' + 1) = p * p ^ k' := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2]
    rw [(chooseNat_mul_prime_mod p hp (p ^ k' * m) (p * p ^ k')).1 (p ^ k') rfl]
    exact ih

/-- Constructive factorization of any positive natural number n = p^k * m with p not dividing m. -/
private lemma factor_out_prime (p : Nat) (hp : IsPrimeNat p) :
    ∀ n : Nat, n > 0 → ∃ k m : Nat, n = p ^ k * m ∧ ¬ (p ∣ m) ∧ m ≥ 1 := by
  have hp2 := hp.1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨q, hq⟩
      have hq0 : q > 0 := by
        cases q with
        | zero => rw [Nat.mul_zero] at hq; omega
        | succ _ => omega
      have hqlt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      rcases ih q hqlt hq0 with ⟨k, m, hqm, hndvd, hm1⟩
      refine ⟨k + 1, m, ?_, hndvd, hm1⟩
      rw [hq, hqm, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], hdvd, hn⟩

-- ============================================================================
-- Section 2: Part 1 — Primitive Elements of F_p[x_0, ..., x_{r-1}]
-- ============================================================================

private lemma isZeroMulti_eq_true_iff (r : Nat) (a : Fin r → Nat) :
    isZeroMulti r a = true ↔ ∀ i : Fin r, a i = 0 := by
  induction r with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ r' ih =>
    dsimp only [isZeroMulti]
    rw [Bool.and_eq_true, beq_iff_eq, ih (fun i => a i.castSucc)]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val < r'
      · exact h1 ⟨i.val, hi⟩
      · have hlt := i.isLt
        have heq : i = ⟨r', Nat.lt_succ_self r'⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i => h i.castSucc, h ⟨r', Nat.lt_succ_self r'⟩⟩

private lemma exists_pos_of_isZeroMulti_false (r : Nat) (a : Fin r → Nat)
    (h : isZeroMulti r a = false) : ∃ i : Fin r, a i > 0 := by
  induction r with
  | zero => dsimp only [isZeroMulti] at h; cases h
  | succ r' ih =>
    dsimp only [isZeroMulti] at h
    cases h1 : isZeroMulti r' (fun i => a i.castSucc)
    · rcases ih (fun i => a i.castSucc) h1 with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · rw [h1, Bool.true_and] at h
      have hne : a ⟨r', Nat.lt_succ_self r'⟩ ≠ 0 := by
        intro hz; rw [hz] at h; cases h
      exact ⟨⟨r', Nat.lt_succ_self r'⟩, by omega⟩

private lemma prodBinom_eq_one_of_disjoint (r : Nat) (a b : Fin r → Nat)
    (h : ∀ i : Fin r, a i = 0 ∨ b i = 0) : prodBinom r a b = 1 := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    dsimp only [prodBinom]
    rw [ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => h i.castSucc), Nat.one_mul]
    rcases h ⟨r', Nat.lt_succ_self r'⟩ with ha | hb
    · rw [ha, chooseNat_zero_right]
    · rw [hb, Nat.add_zero, chooseNat_self]

private lemma prodBinom_single_var (r : Nat) (a b : Fin r → Nat) (i : Fin r)
    (h : ∀ j : Fin r, j ≠ i → a j = 0 ∧ b j = 0) :
    prodBinom r a b = chooseNat (a i + b i) (a i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r' ih =>
    dsimp only [prodBinom]
    by_cases hi : i.val < r'
    · have hne : (⟨r', Nat.lt_succ_self r'⟩ : Fin (r' + 1)) ≠ i := by
        intro heq
        have hval : r' = i.val := congrArg Fin.val heq
        omega
      have hlast := h ⟨r', Nat.lt_succ_self r'⟩ hne
      rw [hlast.1, hlast.2]
      change prodBinom r' (fun j => a j.castSucc) (fun j => b j.castSucc) * 1 = _
      rw [Nat.mul_one]
      have hih := ih (fun j => a j.castSucc) (fun j => b j.castSucc) ⟨i.val, hi⟩ (by
        intro j hj
        apply h j.castSucc
        intro heq
        apply hj
        have hval : j.val = i.val := congrArg Fin.val heq
        exact Fin.ext hval)
      exact hih
    · have hlt := i.isLt
      have heq : i = ⟨r', Nat.lt_succ_self r'⟩ := Fin.ext (by dsimp only; omega)
      subst heq
      have hpref : prodBinom r' (fun j => a j.castSucc) (fun j => b j.castSucc) = 1 := by
        apply prodBinom_eq_one_of_disjoint
        intro j
        have hne : j.castSucc ≠ (⟨r', Nat.lt_succ_self r'⟩ : Fin (r' + 1)) := by
          intro h0
          have hval : j.val = r' := congrArg Fin.val h0
          have hjlt := j.isLt
          omega
        exact Or.inl (h j.castSucc hne).1
      rw [hpref, Nat.one_mul]

private theorem part1_primitives_iff (p r : Nat) (hp : IsPrimeNat p)
    (f : (Fin r → Nat) → Nat) (hred : ∀ e, f e < p) :
    IsPrimitive p r f ↔ ∀ e, f e ≠ 0 → IsPurePrimePower p r e := by
  have hp2 := hp.1
  constructor
  · intro hprim e hfe
    have hf_ndvd : ¬ (p ∣ f e) := by
      intro ⟨q, hq⟩
      have hlt := hred e
      cases q with
      | zero => rw [Nat.mul_zero] at hq; exact hfe hq
      | succ q' =>
        have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (by omega)
        omega
    cases hze : isZeroMulti r e
    · rcases exists_pos_of_isZeroMulti_false r e hze with ⟨i, hi⟩
      -- Constructively check whether all coordinates j ≠ i are 0
      let masked : Fin r → Nat := fun l => if l = i then 0 else e l
      have hsingle : ∀ j : Fin r, j ≠ i → e j = 0 := by
        cases hzm : isZeroMulti r masked
        · exfalso
          rcases exists_pos_of_isZeroMulti_false r masked hzm with ⟨j, hj⟩
          have hji : j ≠ i := by
            intro heq; subst heq; dsimp only [masked] at hj; simp at hj
          dsimp only [masked] at hj; rw [if_neg hji] at hj
          let a : Fin r → Nat := fun l => if l = i then e i else 0
          let b : Fin r → Nat := fun l => if l = i then 0 else e l
          have hab : (fun l => a l + b l) = e := by
            funext l
            dsimp only [a, b]
            by_cases hl : l = i
            · subst hl; simp
            · simp [hl]
          have ha_nz : isZeroMulti r a = false := by
            cases hza : isZeroMulti r a
            · rfl
            · have := (isZeroMulti_eq_true_iff r a).mp hza i
              dsimp only [a] at this; simp at this; omega
          have hb_nz : isZeroMulti r b = false := by
            cases hzb : isZeroMulti r b
            · rfl
            · have := (isZeroMulti_eq_true_iff r b).mp hzb j
              dsimp only [b] at this; rw [if_neg hji] at this; omega
          have hpb : prodBinom r a b = 1 := by
            apply prodBinom_eq_one_of_disjoint
            intro l
            dsimp only [a, b]
            by_cases hl : l = i
            · exact Or.inr (by simp [hl])
            · exact Or.inl (by simp [hl])
          have hEq := hprim a b
          dsimp only [deltaCoeff, sumCoeff] at hEq
          rw [hab, hpb, Nat.mul_one, ha_nz, hb_nz] at hEq
          simp at hEq
          exact hf_ndvd (Nat.dvd_of_mod_eq_zero hEq)
        · intro j hji
          have hz := (isZeroMulti_eq_true_iff r masked).mp hzm j
          dsimp only [masked] at hz
          rw [if_neg hji] at hz
          exact hz
      rcases factor_out_prime p hp (e i) hi with ⟨k, m, hei, hm_ndvd, hm1⟩
      by_cases hm_eq : m = 1
      · refine ⟨i, k, ?_, hsingle⟩
        rw [hei, hm_eq, Nat.mul_one]
      · exfalso
        have hpk_pos : p ^ k > 0 := Nat.pos_of_ne_zero (by
          intro hz; rw [hz, Nat.zero_mul] at hei; omega)
        let a : Fin r → Nat := fun l => if l = i then p ^ k else 0
        let b : Fin r → Nat := fun l => if l = i then (m - 1) * p ^ k else 0
        have hab : (fun l => a l + b l) = e := by
          funext l
          dsimp only [a, b]
          by_cases hl : l = i
          · subst hl
            rw [if_pos rfl, if_pos rfl, hei]
            have : p ^ k + (m - 1) * p ^ k = m * p ^ k := by
              calc p ^ k + (m - 1) * p ^ k = 1 * p ^ k + (m - 1) * p ^ k := by rw [Nat.one_mul]
                _ = (1 + (m - 1)) * p ^ k := by rw [Nat.add_mul]
                _ = m * p ^ k := by congr 1; omega
            rw [this, Nat.mul_comm]
          · rw [if_neg hl, if_neg hl, Nat.add_zero, hsingle l hl]
        have ha_nz : isZeroMulti r a = false := by
          cases hza : isZeroMulti r a
          · rfl
          · have := (isZeroMulti_eq_true_iff r a).mp hza i
            dsimp only [a] at this; simp at this; omega
        have hb_nz : isZeroMulti r b = false := by
          cases hzb : isZeroMulti r b
          · rfl
          · have := (isZeroMulti_eq_true_iff r b).mp hzb i
            dsimp only [b] at this; simp at this
            have hprod : (m - 1) * p ^ k > 0 := Nat.mul_pos (by omega) hpk_pos
            omega
        have hpb : prodBinom r a b = chooseNat (p ^ k * m) (p ^ k) := by
          rw [prodBinom_single_var r a b i (by
            intro l hl; dsimp only [a, b]; rw [if_neg hl, if_neg hl]; exact ⟨rfl, rfl⟩)]
          dsimp only [a, b]
          rw [if_pos rfl, if_pos rfl]
          have hsum : p ^ k + (m - 1) * p ^ k = p ^ k * m := by
            calc p ^ k + (m - 1) * p ^ k = 1 * p ^ k + (m - 1) * p ^ k := by rw [Nat.one_mul]
              _ = (1 + (m - 1)) * p ^ k := by rw [Nat.add_mul]
              _ = m * p ^ k := by congr 1; omega
              _ = p ^ k * m := Nat.mul_comm m (p ^ k)
          rw [hsum]
        have hEq := hprim a b
        dsimp only [deltaCoeff, sumCoeff] at hEq
        rw [hab, hpb, ha_nz, hb_nz] at hEq
        simp at hEq
        have hdvd := Nat.dvd_of_mod_eq_zero hEq
        rcases hp.2 (f e) (chooseNat (p ^ k * m) (p ^ k)) hdvd with h1 | h2
        · exact hf_ndvd h1
        · have hmod := chooseNat_prime_pow_mul_mod p hp m k
          rw [Nat.mod_eq_zero_of_dvd h2] at hmod
          exact hm_ndvd (Nat.dvd_of_mod_eq_zero hmod.symm)
    · exfalso
      have hez := (isZeroMulti_eq_true_iff r e).mp hze
      have hEq := hprim e e
      dsimp only [deltaCoeff, sumCoeff] at hEq
      have hee : (fun i => e i + e i) = e := by
        funext i; rw [hez i]
      have hpb : prodBinom r e e = 1 :=
        prodBinom_eq_one_of_disjoint r e e (fun i => Or.inl (hez i))
      rw [hee, hpb, Nat.mul_one, hze] at hEq
      simp at hEq
      have hlt := hred e
      rw [Nat.mod_eq_of_lt hlt] at hEq
      by_cases h2f : f e + f e < p
      · rw [Nat.mod_eq_of_lt h2f] at hEq; omega
      · have hsub : (f e + f e) % p = f e + f e - p := by
          have hlt2 : f e + f e - p < p := by omega
          calc (f e + f e) % p = ((f e + f e - p) + p) % p := by congr 1; omega
            _ = (f e + f e - p) % p := Nat.add_mod_right _ p
            _ = f e + f e - p := Nat.mod_eq_of_lt hlt2
        rw [hsub] at hEq; omega
  · intro hsupp a b
    dsimp only [deltaCoeff, sumCoeff]
    cases hza : isZeroMulti r a <;> cases hzb : isZeroMulti r b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
      by_cases hfab : f (fun i => a i + b i) = 0
      · rw [hfab, Nat.zero_mul, Nat.zero_mod]
      · rcases hsupp (fun i => a i + b i) hfab with ⟨i, k, hik, hother⟩
        dsimp only at hik hother
        have ha_pos : a i > 0 := by
          rcases exists_pos_of_isZeroMulti_false r a hza with ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; exact hj
          · have := hother j hji; omega
        have hb_pos : b i > 0 := by
          rcases exists_pos_of_isZeroMulti_false r b hzb with ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; exact hj
          · have := hother j hji; omega
        have hpb : prodBinom r a b = chooseNat (p ^ k) (a i) := by
          rw [prodBinom_single_var r a b i (by
            intro j hj; have := hother j hj; omega), hik]
        rw [hpb]
        have hdvd := prime_dvd_chooseNat_prime_pow p hp k (a i) ha_pos (by omega)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.mul_left_comm, Nat.mul_mod_right]
    · have hbz := (isZeroMulti_eq_true_iff r b).mp hzb
      have hab : (fun i => a i + b i) = a := by funext i; rw [hbz i, Nat.add_zero]
      have hpb : prodBinom r a b = 1 :=
        prodBinom_eq_one_of_disjoint r a b (fun i => Or.inr (hbz i))
      rw [hab, hpb, Nat.mul_one]
      simp
    · have haz := (isZeroMulti_eq_true_iff r a).mp hza
      have hab : (fun i => a i + b i) = b := by funext i; rw [haz i, Nat.zero_add]
      have hpb : prodBinom r a b = 1 :=
        prodBinom_eq_one_of_disjoint r a b (fun i => Or.inl (haz i))
      rw [hab, hpb, Nat.mul_one]
      simp
    · have haz := (isZeroMulti_eq_true_iff r a).mp hza
      have hbz := (isZeroMulti_eq_true_iff r b).mp hzb
      have hab : (fun i => a i + b i) = a := by funext i; rw [hbz i, Nat.add_zero]
      have hfa0 : f a = 0 := by
        by_cases hz : f a = 0
        · exact hz
        · exfalso
          rcases hsupp a hz with ⟨i, k, hik, _⟩
          have hpk : p ^ k ≥ 1 := Nat.one_le_pow k p (by omega)
          have := haz i
          omega
      have hfb0 : f b = 0 := by
        have hba : b = a := by funext i; rw [haz i, hbz i]
        rw [hba]; exact hfa0
      rw [hab, hfa0, hfb0]
      simp

-- ============================================================================
-- Section 3: Parts 2 and 3 — Mod-2 Steenrod Algebra Frobenius Closure & Injectivity
-- ============================================================================

private lemma iterSqFrob_spec (m : Nat) (hm : m ≥ 1) (I : List Nat)
    (hadm : Admissible I) (hexc : excess I < m) (k : Nat) :
    Admissible (iterSqFrob m I k) ∧
    m + seqDeg (iterSqFrob m I k) = (m + seqDeg I) * 2 ^ k ∧
    (match iterSqFrob m I k with
     | [] => True
     | a :: _ => m + seqDeg (iterSqFrob m I k) ≥ 2 * a) := by
  induction k with
  | zero =>
    dsimp only [iterSqFrob]
    refine ⟨hadm, by rw [Nat.pow_zero, Nat.mul_one], ?_⟩
    cases I with
    | nil => trivial
    | cons a rest =>
      dsimp only [excess] at hexc
      omega
  | succ k' ih =>
    rcases ih with ⟨ih_adm, ih_deg, ih_head⟩
    dsimp only [iterSqFrob]
    have hdeg_new : m + seqDeg ((m + seqDeg (iterSqFrob m I k')) :: iterSqFrob m I k') =
        (m + seqDeg I) * 2 ^ (k' + 1) := by
      dsimp only [seqDeg]
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← ih_deg]
      omega
    have hadm_new : Admissible ((m + seqDeg (iterSqFrob m I k')) :: iterSqFrob m I k') := by
      cases hJ : iterSqFrob m I k' with
      | nil =>
        dsimp only [Admissible]
        omega
      | cons a rest =>
        dsimp only [Admissible]
        rw [hJ] at ih_adm ih_head
        exact ⟨ih_head, ih_adm⟩
    have hhead_new : m + seqDeg ((m + seqDeg (iterSqFrob m I k')) :: iterSqFrob m I k') ≥
        2 * (m + seqDeg (iterSqFrob m I k')) := by
      dsimp only [seqDeg]
      omega
    exact ⟨hadm_new, hdeg_new, hhead_new⟩

private lemma excess_le_seqDeg (I : List Nat) : excess I ≤ seqDeg I := by
  cases I with
  | nil => exact Nat.le_refl 0
  | cons a rest =>
    dsimp only [excess, seqDeg]
    omega

private lemma filter_eq_self_of_forall {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.filter]
    rw [h x (List.Mem.head xs)]
    dsimp only
    rw [ih (fun y hy => h y (List.Mem.tail x hy))]

private lemma part3_injectivity (k : Nat) (terms : List (List Nat))
    (ht : ∀ I ∈ terms, Admissible I ∧ seqDeg I = k) (I : List Nat) :
    steenrodCoeff (unstableRestrict (k + 1) terms) I = steenrodCoeff terms I := by
  have hfilt : unstableRestrict (k + 1) terms = terms := by
    dsimp only [unstableRestrict]
    apply filter_eq_self_of_forall
    intro J hJ
    have hdeg := (ht J hJ).2
    have hexc := excess_le_seqDeg J
    exact decide_eq_true (by omega)
  rw [hfilt]

-- ============================================================================
-- Section 4: Part 4 — Adams Operation psi^2 on KU Counterexample
-- ============================================================================

private lemma part4_adams_psi2 :
    (∀ (n : Nat) (x y : Int), adamsPsi2 n (x + y) = adamsPsi2 n x + adamsPsi2 n y) ∧
    (¬ ∃ ψ : Int → Int → Int,
        ψ 0 1 = adamsPsi2 0 1 ∧ ∀ n : Int, ψ (n + 1) 1 = 2 * ψ n 1) ∧
    (¬ ∃ θ : Int → Int, θ 1 = adamsPsi2 0 1 ∧ θ 1 = adamsPsi2 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x y
    dsimp only [adamsPsi2]
    exact Int.mul_add (Int.ofNat (2 ^ n)) x y
  · rintro ⟨ψ, h0, hstep⟩
    have h := hstep (-1)
    have hzero : (-1 : Int) + 1 = 0 := rfl
    rw [hzero, h0] at h
    have ha0 : adamsPsi2 0 1 = 1 := rfl
    rw [ha0] at h
    omega
  · rintro ⟨θ, h0, h1⟩
    have ha0 : adamsPsi2 0 1 = 1 := rfl
    have ha1 : adamsPsi2 1 1 = 2 := rfl
    rw [ha0] at h0
    rw [ha1] at h1
    omega

end OMA.S_mo_387337

-- ============================================================================
-- Final Exported Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_387337.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact OMA.S_mo_387337.part1_primitives_iff
  · intro m hm I hadm hexc k
    have h := OMA.S_mo_387337.iterSqFrob_spec m hm I hadm hexc k
    exact ⟨h.1, h.2.1⟩
  · intro I _
    exact OMA.S_mo_387337.excess_le_seqDeg I
  · exact OMA.S_mo_387337.part3_injectivity
  · exact OMA.S_mo_387337.part4_adams_psi2
