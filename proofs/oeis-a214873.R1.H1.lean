import OMAReductions.R_oeis_a214873_R1

-- Write m = 2^a 3^b 5^c r with r coprime to 30. Moving one prime factor to a smaller prime
-- gives a smaller number with at least as many divisors unless a >= b >= c >= (exponents in r);
-- a few explicit swaps (by 5/8, 5/6, 5/9 and 4/5) then force 4, 3 and 5 to divide m.

namespace OMAHelp_a214873
open OMA.S_oeis_a214873

theorem dpow (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem dmul (x y : ℕ) (h : Nat.Coprime x y) :
    (x * y).divisors.card = x.divisors.card * y.divisors.card :=
  Nat.Coprime.card_divisors_mul h

theorem F (a b c r : ℕ) (h2 : Nat.Coprime 2 r) (h3 : Nat.Coprime 3 r) (h5 : Nat.Coprime 5 r) :
    (2 ^ a * 3 ^ b * 5 ^ c * r).divisors.card = (a + 1) * (b + 1) * (c + 1) * r.divisors.card := by
  have c23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by norm_num)
  have c235 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow a c (by norm_num)) (Nat.Coprime.pow b c (by norm_num))
  have cr : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) r :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (h2.pow_left a) (h3.pow_left b)) (h5.pow_left c)
  rw [dmul _ _ cr, dmul _ _ c235, dmul _ _ c23, dpow 2 a Nat.prime_two, dpow 3 b Nat.prime_three,
    dpow 5 c Nat.prime_five]

theorem split (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ∃ e s, n = p ^ e * s ∧ Nat.Coprime p s ∧ s ∣ n :=
  ⟨n.factorization p, ordCompl[p] n, (Nat.ordProj_mul_ordCompl_eq_self n p).symm,
    Nat.coprime_ordCompl hp hn, Nat.ordCompl_dvd n p⟩

theorem noless (m : ℕ) (hm : IsHighlyComposite m) (y : ℕ) (hy1 : 1 ≤ y) (hy : y < m)
    (hd : m.divisors.card ≤ y.divisors.card) : False := by
  have := hm.2 y hy1 hy
  omega

theorem cop_of_dvd {p s n : ℕ} (h : Nat.Coprime p n) (hs : s ∣ n) : Nat.Coprime p s :=
  Nat.Coprime.coprime_dvd_right hs h
theorem lba (m a b c r : ℕ) (hm : IsHighlyComposite m) (h60 : 60 ≤ m) (hr0 : r ≠ 0)
    (r2 : Nat.Coprime 2 r) (r3 : Nat.Coprime 3 r) (r5 : Nat.Coprime 5 r)
    (em : m = 2 ^ a * 3 ^ b * 5 ^ c * r)
    (dm : m.divisors.card = (a + 1) * (b + 1) * (c + 1) * r.divisors.card)
    (hrpos : 0 < r.divisors.card) :
    b ≤ a := by
  by_contra hlt
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine noless m hm (2 ^ (a + 1) * 3 ^ b' * 5 ^ c * r) (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ ?_
  · have : (2 ^ (a + 1) * 3 ^ b' * 5 ^ c * r) * 3 = m * 2 := by rw [em]; ring
    omega
  · rw [F _ _ _ _ r2 r3 r5, dm]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    nlinarith

theorem lcb (m a b c r : ℕ) (hm : IsHighlyComposite m) (h60 : 60 ≤ m) (hr0 : r ≠ 0)
    (r2 : Nat.Coprime 2 r) (r3 : Nat.Coprime 3 r) (r5 : Nat.Coprime 5 r)
    (em : m = 2 ^ a * 3 ^ b * 5 ^ c * r)
    (dm : m.divisors.card = (a + 1) * (b + 1) * (c + 1) * r.divisors.card)
    (hrpos : 0 < r.divisors.card) :
    c ≤ b := by
  by_contra hlt
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  refine noless m hm (2 ^ a * 3 ^ (b + 1) * 5 ^ c' * r) (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ ?_
  · have : (2 ^ a * 3 ^ (b + 1) * 5 ^ c' * r) * 5 = m * 3 := by rw [em]; ring
    omega
  · rw [F _ _ _ _ r2 r3 r5, dm]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_assoc, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith

theorem caseA (m a b : ℕ) (hm : IsHighlyComposite m) (h60 : 60 ≤ m)
    (em : m = 2 ^ a * 3 ^ b * 5 ^ 0 * 1)
    (dm : m.divisors.card = (a + 1) * (b + 1) * (0 + 1) * (1 : ℕ).divisors.card)
    (hba : b ≤ a) : False := by
  have dr1 : (1 : ℕ).divisors.card = 1 := by decide
  rw [dr1] at dm
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · -- b ≤ 1, so a ≥ 5
      have ha : 5 ≤ a := by
        by_contra ha
        have : m ≤ 2 ^ 4 * 3 ^ 1 * 5 ^ 0 * 1 := by
          rw [em]
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
      refine noless m hm (2 ^ a' * 3 ^ b * 5 ^ 1 * 1) (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ ?_
      · have : (2 ^ a' * 3 ^ b * 5 ^ 1 * 1) * 8 = m * 5 := by rw [em]; ring
        omega
      · rw [F _ _ _ _ (by norm_num) (by norm_num) (by norm_num), dm, dr1]
        nlinarith
    · -- b = 2, so a ≥ 3
      have hb : b = 2 := by omega
      subst hb
      have ha : 3 ≤ a := by
        by_contra ha
        have : m ≤ 2 ^ 2 * 3 ^ 2 * 5 ^ 0 * 1 := by
          rw [em]
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      refine noless m hm (2 ^ a' * 3 ^ 1 * 5 ^ 1 * 1) (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ ?_
      · have : (2 ^ a' * 3 ^ 1 * 5 ^ 1 * 1) * 6 = m * 5 := by rw [em]; ring
        omega
      · rw [F _ _ _ _ (by norm_num) (by norm_num) (by norm_num), dm, dr1]
        nlinarith
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    refine noless m hm (2 ^ a * 3 ^ b' * 5 ^ 1 * 1) (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ ?_
    · have : (2 ^ a * 3 ^ b' * 5 ^ 1 * 1) * 9 = m * 5 := by rw [em]; ring
      omega
    · rw [F _ _ _ _ (by norm_num) (by norm_num) (by norm_num), dm, dr1]
      simp only [Nat.mul_one, Nat.zero_add]
      rw [Nat.mul_assoc (a + 1)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem caseB (m a b r : ℕ) (hm : IsHighlyComposite m) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (r2 : Nat.Coprime 2 r) (r3 : Nat.Coprime 3 r) (r5 : Nat.Coprime 5 r)
    (em : m = 2 ^ a * 3 ^ b * 5 ^ 0 * r)
    (dm : m.divisors.card = (a + 1) * (b + 1) * (0 + 1) * r.divisors.card)
    (hrpos : 0 < r.divisors.card) : False := by
  -- a prime q ≥ 7 divides r; moving one factor q to 5 lowers m
    obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr1
    have hq2 : q ≠ 2 := fun h => by subst h; exact absurd (Nat.dvd_gcd (dvd_refl 2) hqr) (by rw [r2]; norm_num)
    have hq3 : q ≠ 3 := fun h => by subst h; exact absurd (Nat.dvd_gcd (dvd_refl 3) hqr) (by rw [r3]; norm_num)
    have hq5 : q ≠ 5 := fun h => by subst h; exact absurd (Nat.dvd_gcd (dvd_refl 5) hqr) (by rw [r5]; norm_num)
    have hq7 : 5 < q := by
      by_contra h
      have h2 := hq.two_le
      obtain rfl | rfl | rfl | rfl : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      · exact hq2 rfl
      · exact hq3 rfl
      · exact absurd hq (by norm_num)
      · exact hq5 rfl
    obtain ⟨e, s, es, cs, ds⟩ := split r q hq hr0
    have he : 1 ≤ e := by
      by_contra he0
      have : e = 0 := by omega
      subst this
      simp at es
      subst es
      exact absurd (Nat.dvd_gcd (dvd_refl q) hqr) (by rw [cs]; exact hq.ne_one ∘ Nat.dvd_one.1)
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have s2 : Nat.Coprime 2 s := cop_of_dvd r2 ds
    have s3 : Nat.Coprime 3 s := cop_of_dvd r3 ds
    have s5 : Nat.Coprime 5 s := cop_of_dvd r5 ds
    have cq : ∀ t, Nat.Coprime t q → Nat.Coprime t s → Nat.Coprime t (q ^ e' * s) :=
      fun t h1 h2 => Nat.Coprime.mul_right (h1.pow_right _) h2
    have q2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
    have q3 : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (Ne.symm hq3)
    have q5 : Nat.Coprime 5 q := (Nat.coprime_primes Nat.prime_five hq).2 (Ne.symm hq5)
    have dr : r.divisors.card = (e' + 2) * s.divisors.card := by
      rw [es, dmul _ _ (Nat.Coprime.pow_left _ cs), dpow q _ hq]
    have dY : (q ^ e' * s).divisors.card = (e' + 1) * s.divisors.card := by
      rw [dmul _ _ (Nat.Coprime.pow_left _ cs), dpow q _ hq]
    refine noless m hm (2 ^ a * 3 ^ b * 5 ^ 1 * (q ^ e' * s)) ?_ ?_ ?_
    · have : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at es; exact hr0 es)
      have : 0 < q := hq.pos
      apply Nat.one_le_iff_ne_zero.2
      positivity
    · have : (2 ^ a * 3 ^ b * 5 ^ 1 * (q ^ e' * s)) * q = m * 5 := by rw [em, es]; ring
      have h5 : m * 5 < m * q := Nat.mul_lt_mul_of_pos_left hq7
        (by rw [em]; have : 0 < r := Nat.pos_of_ne_zero hr0; positivity)
      nlinarith
    · rw [F _ _ _ _ (cq 2 q2 s2) (cq 3 q3 s3) (cq 5 q5 s5), dm, dr, dY]
      have : 0 < s.divisors.card := by rw [dr] at hrpos; exact Nat.pos_of_mul_pos_left hrpos
      have hk : 0 < (a + 1) * (b + 1) := by positivity
      calc (a + 1) * (b + 1) * (0 + 1) * ((e' + 2) * s.divisors.card)
          = ((a + 1) * (b + 1)) * (e' + 2) * s.divisors.card := by ring
        _ ≤ ((a + 1) * (b + 1)) * (2 * (e' + 1)) * s.divisors.card := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
        _ = (a + 1) * (b + 1) * (1 + 1) * ((e' + 1) * s.divisors.card) := by ring

theorem lha (m a b c r : ℕ) (hm : IsHighlyComposite m) (h60 : 60 ≤ m) (hr0 : r ≠ 0)
    (r2 : Nat.Coprime 2 r) (r3 : Nat.Coprime 3 r) (r5 : Nat.Coprime 5 r)
    (em : m = 2 ^ a * 3 ^ b * 5 ^ c * r)
    (dm : m.divisors.card = (a + 1) * (b + 1) * (c + 1) * r.divisors.card)
    (hrpos : 0 < r.divisors.card) (hba : b ≤ a) (hcb : c ≤ b) (hc : 1 ≤ c) :
    2 ≤ a := by
  by_contra ha
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  have hc1 : c = 1 := by omega
  subst ha1 hb1 hc1
  refine noless m hm (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * r)
    (by have : 0 < r := Nat.pos_of_ne_zero hr0; apply Nat.one_le_iff_ne_zero.2; positivity) ?_ ?_
  · have : (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * r) * 5 = m * 4 := by rw [em]; ring
    omega
  · rw [F _ _ _ _ r2 r3 r5, dm]

end OMAHelp_a214873

open OMA.S_oeis_a214873 OMAHelp_a214873 in
theorem OMA.solution : OMA.R_oeis_a214873_R1.H1 := by
  intro m hm h60
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a, m1, e1, c1, d1⟩ := split m 2 Nat.prime_two hm0
  have hm1 : m1 ≠ 0 := by rintro rfl; simp at e1; omega
  obtain ⟨b, m2, e2, c2, d2⟩ := split m1 3 Nat.prime_three hm1
  have hm2 : m2 ≠ 0 := by rintro rfl; simp at e2; omega
  obtain ⟨c, r, e3, c3, d3⟩ := split m2 5 Nat.prime_five hm2
  have hr0 : r ≠ 0 := by rintro rfl; simp at e3; omega
  have r2 : Nat.Coprime 2 r := cop_of_dvd c1 ((d3.trans d2))
  have r3 : Nat.Coprime 3 r := cop_of_dvd c2 d3
  have r5 : Nat.Coprime 5 r := c3
  have em : m = 2 ^ a * 3 ^ b * 5 ^ c * r := by rw [e1, e2, e3]; ring
  have dm := F a b c r r2 r3 r5
  rw [← em] at dm
  have hrpos : 0 < r.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hr0⟩
  -- exponent of 3 at most exponent of 2
  have hba := lba m a b c r hm h60 hr0 r2 r3 r5 em dm hrpos
  have hcb := lcb m a b c r hm h60 hr0 r2 r3 r5 em dm hrpos
  have hc : 1 ≤ c := by
    by_contra hc0
    have hc0 : c = 0 := by omega
    subst hc0
    by_cases hr1 : r = 1
    · subst hr1
      exact caseA m a b hm h60 em dm hba
    · exact caseB m a b r hm hr0 hr1 r2 r3 r5 em dm hrpos
  have ha := lha m a b c r hm h60 hr0 r2 r3 r5 em dm hrpos hba hcb hc
  have h4 : 4 ∣ m := by
    rw [em]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (pow_dvd_pow 2 ha) _) _) _
  have h3 : 3 ∣ m := by
    rw [em]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (dvd_pow_self 3 (by omega)) _) _) _
  have h5 : 5 ∣ m := by
    rw [em]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _) _
  have h12 : 12 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h3
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 5) h12 h5
