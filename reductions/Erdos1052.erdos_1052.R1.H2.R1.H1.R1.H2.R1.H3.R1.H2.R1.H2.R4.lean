import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-! Reduction R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2:
the e = 4 mod 8 branch of the unitary-perfect analysis, split by the 2-adic valuation
k = v2(a) of the binary exponent a = padicValNat 2 n, an axis orthogonal to the e-sieve
of the R1 reduction of this step.

The Finset hypothesis of the step excludes k = r for every 2 <= r <= 32 with r != 20, so
after discarding a = 0 (impossible: every factor 1 + p^j of 2n strictly exceeds p^j) and
the odd case with 3 not dividing n (proved below: 3 divides 2^a + 1, so a simple prime
p = 2 mod 3 would supply a second factor 3 and 9 would divide the prime product
prod_P q over distinct primes; if 3 does not divide n, every simple prime is 1 mod 3 and
the balance equation reads 0 = 1 modulo 3), the surviving cases are exactly
H1: a odd and 3 | n, H2: k = 1, H3: k = 20, H4: k >= 33.
Proving H1, H2, H3 and H4 proves the step. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. The odd-a case: kernel-level facts.

theorem two_pow_add_one_zmod {a : ℕ} (ha : Odd a) : (2 : ZMod 3) ^ a + 1 = 0 := by
  obtain ⟨k, hk⟩ := ha
  subst hk
  rw [pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  decide

theorem two_pow_succ_zmod {a : ℕ} (ha : Odd a) : (2 : ZMod 3) ^ (a + 1) = 1 := by
  obtain ⟨k, hk⟩ := ha
  subst hk
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
    show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]

theorem five_pow_even_zmod {e : ℕ} (hev : Even e) : (5 : ZMod 3) ^ e = 1 := by
  obtain ⟨j, hj⟩ := hev
  have h2j : e = 2 * j := by omega
  rw [h2j, pow_mul, show (5 : ZMod 3) ^ 2 = 1 by decide, one_pow]

theorem three_dvd_two_pow_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  have hz := two_pow_add_one_zmod ha
  exact (ZMod.natCast_eq_zero_iff _ 3).mp (by push_cast [Nat.cast_pow]; exact hz)

-- A simple prime p = 2 mod 3 cannot occur when a is odd: 3 divides both 2^a + 1 and p + 1,
-- so 9 divides the prime product on the right of the balance equation, impossible for a
-- product of distinct primes.
theorem no_simple_two_mod_three {a e : ℕ} {P : Finset ℕ}
    (hP2 : ∀ q ∈ P, q.Prime)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (ha : Odd a) {p : ℕ} (hp : p ∈ P) (hpp : p.Prime) (hp3 : p % 3 = 2) : False := by
  obtain ⟨x, hx⟩ := three_dvd_two_pow_add_one ha
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero (show (p + 1) % 3 = 0 by omega)
  have h9 : 9 ∣ (2 ^ a + 1) * (p + 1) := ⟨x * y, by rw [hx, hy]; ring⟩
  have h2 : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1)
      = (2 ^ a + 1) * (p + 1) * ((1 + 5 ^ e) * ∏ q ∈ P.erase p, (q + 1)) := by
    rw [← Finset.mul_prod_erase P (fun q => q + 1) hp]
    ring
  have h9L : 9 ∣ (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) :=
    h9.trans (by rw [h2]; exact Nat.dvd_mul_right _ _)
  have h9R : 9 ∣ 2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q := by rw [← E]; exact h9L
  have hc2 : Nat.Coprime 9 (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right (a + 1) (by decide : Nat.Coprime 9 2)
  have hc5 : Nat.Coprime 9 (5 ^ e) :=
    Nat.Coprime.pow_right e (by decide : Nat.Coprime 9 5)
  rw [mul_assoc, mul_comm (2 ^ (a + 1)) (5 ^ e * ∏ q ∈ P, q)] at h9R
  have hY : 9 ∣ 5 ^ e * ∏ q ∈ P, q := Nat.Coprime.dvd_of_dvd_mul_right hc2 h9R
  rw [mul_comm (5 ^ e) (∏ q ∈ P, q)] at hY
  have hP9 : 9 ∣ ∏ q ∈ P, q := Nat.Coprime.dvd_of_dvd_mul_right hc5 hY
  obtain ⟨w, hw⟩ := hP9
  have h3q : 3 ∣ ∏ q ∈ P, q := ⟨3 * w, by rw [hw]; ring⟩
  obtain ⟨q0, hq0P, hq0d⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3q
  have hq03 : q0 = 3 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP2 q0 hq0P)).mp hq0d).symm
  have h3P : 3 ∈ P := by rw [← hq03]; exact hq0P
  have hprod3 : ∏ q ∈ P, q = 3 * ∏ q ∈ P.erase 3, q :=
    (Finset.mul_prod_erase P (fun q => q) h3P).symm
  rw [hprod3] at hw
  rw [show (9 : ℕ) * w = 3 * (3 * w) from by ring] at hw
  have h3e : 3 ∣ ∏ q ∈ P.erase 3, q :=
    ⟨w, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hw⟩
  obtain ⟨q1, hq1P, hq1d⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3e
  have hq1m : q1 ∈ P := (Finset.mem_erase.mp hq1P).right
  have hq13 : q1 = 3 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP2 q1 hq1m)).mp hq1d).symm
  exact absurd hq13 (Finset.mem_erase.mp hq1P).left

-- If a is odd and 3 does not divide n, the balance equation is 0 = 1 modulo 3.
theorem odd_no_three_false {n a e : ℕ} {P : Finset ℕ}
    (hP2 : ∀ q ∈ P, q.Prime) (hPn : ∀ q ∈ P, q ∣ n)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (ha : Odd a) (hev : Even e) (hn3 : 3 ∣ n → False) : False := by
  have hqz : ∀ q ∈ P, ((q : ℕ) : ZMod 3) = 1 := by
    intro q hq
    have hq1 : q % 3 = 1 := by
      rcases Nat.lt_trichotomy (q % 3) 1 with h0 | h1 | h2
      · have hz3 : q % 3 = 0 := by omega
        have hd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz3
        have heqq : q = 3 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP2 q hq)).mp hd3).symm
        exact (hn3 (by rw [← heqq]; exact hPn q hq)).elim
      · exact h1
      · have hc2 : q % 3 = 2 := by omega
        exact (no_simple_two_mod_three hP2 E ha hq (hP2 q hq) hc2).elim
    have hd : 3 * (q / 3) + q % 3 = q := Nat.div_add_mod q 3
    rw [show q = 3 * (q / 3) + q % 3 from hd.symm]
    push_cast [Nat.cast_add, Nat.cast_mul]
    have h3z : (3 : ZMod 3) = 0 := by decide
    rw [h3z, zero_mul, zero_add, hq1]
    exact Nat.cast_one
  have hZ : (((2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) : ℕ) : ZMod 3)
      = ((2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q : ℕ) : ZMod 3) := by rw [E]
  push_cast at hZ
  rw [two_pow_add_one_zmod ha, zero_mul, zero_mul, two_pow_succ_zmod ha,
    five_pow_even_zmod hev, Finset.prod_eq_one hqz] at hZ
  revert hZ
  decide

-- Section 2. The four open cases.

-- H1: a is odd and 3 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    Odd (padicValNat 2 n) → 3 ∣ n →
    padicValNat 2 n ≤ A

-- H2: v2(a) = 1.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

-- H3: v2(a) = 20 or v2(a) = 24 (the residues in 2..32 the Finset sieve leaves open).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    (padicValNat 2 n % 2 ^ 21 = 2 ^ 20 ∨ padicValNat 2 n % 2 ^ 25 = 2 ^ 24) →
    padicValNat 2 n ≤ A

-- H4: v2(a) >= 33.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- Section 3. The assembly.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  have hmax0 : A1 ≤ max A1 (max A2 (max A3 A4)) := le_max_left A1 _
  have hmax1 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    Nat.le_trans (le_max_left A2 (max A3 A4)) (le_max_right A1 (max A2 (max A3 A4)))
  have hmax2 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    Nat.le_trans (le_max_left A3 A4)
      (Nat.le_trans (le_max_right A2 (max A3 A4)) (le_max_right A1 (max A2 (max A3 A4))))
  have hmax3 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    Nat.le_trans (le_max_right A3 A4)
      (Nat.le_trans (le_max_right A2 (max A3 A4)) (le_max_right A1 (max A2 (max A3 A4))))
  refine ⟨max A1 (max A2 (max A3 A4)),
    fun n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 => ?_⟩
  obtain ⟨hP2', h5nP, E⟩ := setup hn hS
  set P : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) with hPdef
  set a := padicValNat 2 n with hadef
  set e := n.factorization 5 with hedef
  have hP2 : ∀ q ∈ P, q.Prime := fun q hq => (hP2' q hq).1
  have hPn : ∀ q ∈ P, q ∣ n := by
    intro q hq
    rw [hPdef] at hq
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · rw [ha0] at E
    norm_num at E
    rw [mul_assoc, mul_assoc] at E
    have h2E : (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) = 5 ^ e * ∏ q ∈ P, q :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) E
    have hpos : 0 < ∏ q ∈ P, (q + 1) := Finset.prod_pos (fun q _ => Nat.succ_pos q)
    have hle : ∏ q ∈ P, q ≤ ∏ q ∈ P, (q + 1) :=
      Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
    have hlt : 5 ^ e * ∏ q ∈ P, q < (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) := by
      refine Nat.lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right (show 5 ^ e < 1 + 5 ^ e by omega) hpos)
      exact Nat.mul_le_mul_left _ hle
    rw [h2E] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  · set k := padicValNat 2 a with hkdef
    have hdvd : 2 ^ k ∣ a :=
      (Nat.pow_dvd_iff_le_padicValNat (show (2 : ℕ) ≠ 1 by decide) (show a ≠ 0 by omega)).mpr
        (le_refl k)
    have hnot : ¬ 2 ^ (k + 1) ∣ a := by
      intro hdvd2
      have hle := (Nat.pow_dvd_iff_le_padicValNat (show (2 : ℕ) ≠ 1 by decide)
        (show a ≠ 0 by omega)).mp hdvd2
      omega
    obtain ⟨m, hkm⟩ := hdvd
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact absurd (⟨j, by rw [hkm, hj, pow_succ]; ring⟩ : 2 ^ (k + 1) ∣ a) hnot
    · have hmod1 : m % 2 = 1 := by rw [hj]; omega
      have hsplit : a = 2 ^ k + j * 2 ^ (k + 1) := by rw [hkm, hj, pow_succ]; ring
      have hlt2 : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hak : a % 2 ^ (k + 1) = 2 ^ k := by
        rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero, one_mul] at hkm
        have haodd : Odd a := by rw [hkm]; exact ⟨j, hj⟩
        by_cases h3n : 3 ∣ n
        · exact Nat.le_trans
            (hA1 n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 haodd h3n) hmax0
        · exact (odd_no_three_false hP2 hPn E haodd hev h3n).elim
      · by_cases hk1 : k = 1
        · rw [hk1] at hak
          exact Nat.le_trans
            (hA2 n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 hak) hmax1
        · by_cases hk20 : k = 20
          · rw [hk20] at hak
            exact Nat.le_trans
              (hA3 n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 (Or.inl hak))
              hmax2
          · by_cases hk24 : k = 24
            · rw [hk24] at hak
              exact Nat.le_trans
                (hA3 n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 (Or.inr hak))
                hmax2
            · rcases Nat.lt_or_ge k 33 with hk33 | hkge
              · have hmem : k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
                  rcases Nat.lt_or_ge k 16 with h | h
                  ·
                      rcases Nat.lt_or_ge k 9 with h | h
                      ·
                          rcases Nat.lt_or_ge k 5 with h | h
                          ·
                              rcases Nat.lt_or_ge k 3 with h | h
                              ·
                                  have hc : k = 2 := by omega
                                  rw [hc]
                                  simp
                              ·
                                  rcases Nat.lt_or_ge k 4 with h | h
                                  ·
                                      have hc : k = 3 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 4 := by omega
                                      rw [hc]
                                      simp
                          ·
                              rcases Nat.lt_or_ge k 7 with h | h
                              ·
                                  rcases Nat.lt_or_ge k 6 with h | h
                                  ·
                                      have hc : k = 5 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 6 := by omega
                                      rw [hc]
                                      simp
                              ·
                                  rcases Nat.lt_or_ge k 8 with h | h
                                  ·
                                      have hc : k = 7 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 8 := by omega
                                      rw [hc]
                                      simp
                      ·
                          rcases Nat.lt_or_ge k 12 with h | h
                          ·
                              rcases Nat.lt_or_ge k 10 with h | h
                              ·
                                  have hc : k = 9 := by omega
                                  rw [hc]
                                  simp
                              ·
                                  rcases Nat.lt_or_ge k 11 with h | h
                                  ·
                                      have hc : k = 10 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 11 := by omega
                                      rw [hc]
                                      simp
                          ·
                              rcases Nat.lt_or_ge k 14 with h | h
                              ·
                                  rcases Nat.lt_or_ge k 13 with h | h
                                  ·
                                      have hc : k = 12 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 13 := by omega
                                      rw [hc]
                                      simp
                              ·
                                  rcases Nat.lt_or_ge k 15 with h | h
                                  ·
                                      have hc : k = 14 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 15 := by omega
                                      rw [hc]
                                      simp
                  ·
                      rcases Nat.lt_or_ge k 25 with h | h
                      ·
                          rcases Nat.lt_or_ge k 19 with h | h
                          ·
                              rcases Nat.lt_or_ge k 17 with h | h
                              ·
                                  have hc : k = 16 := by omega
                                  rw [hc]
                                  simp
                              ·
                                  rcases Nat.lt_or_ge k 18 with h | h
                                  ·
                                      have hc : k = 17 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 18 := by omega
                                      rw [hc]
                                      simp
                          ·
                              rcases Nat.lt_or_ge k 22 with h | h
                              ·
                                  rcases Nat.lt_or_ge k 21 with h | h
                                  ·
                                      have hc : k = 19 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 21 := by omega
                                      rw [hc]
                                      simp
                              ·
                                  rcases Nat.lt_or_ge k 23 with h | h
                                  ·
                                      have hc : k = 22 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 23 := by omega
                                      rw [hc]
                                      simp
                      ·
                          rcases Nat.lt_or_ge k 29 with h | h
                          ·
                              rcases Nat.lt_or_ge k 27 with h | h
                              ·
                                  rcases Nat.lt_or_ge k 26 with h | h
                                  ·
                                      have hc : k = 25 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 26 := by omega
                                      rw [hc]
                                      simp
                              ·
                                  rcases Nat.lt_or_ge k 28 with h | h
                                  ·
                                      have hc : k = 27 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 28 := by omega
                                      rw [hc]
                                      simp
                          ·
                              rcases Nat.lt_or_ge k 31 with h | h
                              ·
                                  rcases Nat.lt_or_ge k 30 with h | h
                                  ·
                                      have hc : k = 29 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 30 := by omega
                                      rw [hc]
                                      simp
                              ·
                                  rcases Nat.lt_or_ge k 32 with h | h
                                  ·
                                      have hc : k = 31 := by omega
                                      rw [hc]
                                      simp
                                  ·
                                      have hc : k = 32 := by omega
                                      rw [hc]
                                      simp
                exact absurd hak (hR k hmem)
              · have h33 : 2 ^ 33 ∣ a := by
                  refine ⟨2 ^ (k - 33) * m, ?_⟩
                  have hp : 2 ^ k = 2 ^ 33 * 2 ^ (k - 33) := by
                    conv_lhs => rw [show k = 33 + (k - 33) by omega]
                    rw [pow_add]
                  rw [hkm, hp]
                  ring
                exact Nat.le_trans
                  (hA4 n hn hS hN hev esieve hodd a147 hR hp3 hmod8 h313 h157 h79 h52 h33) hmax3
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R4
