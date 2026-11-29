import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
# No unitary perfect number has exactly six distinct prime factors

Elementary 10-case proof that `Erdos1052.IsUnitaryPerfect n` implies `n.primeFactors.card ≠ 6`.
-/

namespace OMA.Helpers

private theorem upe6_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private theorem upe6_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private theorem upe6_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upe6_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

private theorem upe6_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

private theorem upe6_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upe6_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upe6_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

private theorem upe6_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

private theorem upe6_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upe6_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upe6_pf_prod n T hT
  · intro d hd
    exact upe6_right_inv n hn d hd
  · intro T _
    rfl

private theorem upe6_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upe6_sum_eq_prod n h.2, upe6_sum_all n h.2, h.1]
  ring

private theorem upe6_master_bound {a q1 q2 q3 q4 q5 A B1 B2 B3 B4 B5 : ℕ}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4) (hq5 : 0 < q5)
    (heq : (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) =
      2 ^ (a + 1) * q1 * q2 * q3 * q4 * q5)
    (ha : A ≤ a) (h1 : B1 ≤ q1) (h2 : B2 ≤ q2) (h3 : B3 ≤ q3) (h4 : B4 ≤ q4) (h5 : B5 ≤ q5) :
    2 ^ (A + 1) * (B1 * B2 * B3 * B4 * B5) ≤
      (1 + 2 ^ A) * ((1 + B1) * (1 + B2) * (1 + B3) * (1 + B4) * (1 + B5)) := by
  have ha_pow : 2 ^ (A + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2a : 2 ^ (A + 1) * (1 + 2 ^ a) ≤ 2 ^ (a + 1) * (1 + 2 ^ A) := by
    have hmul : 2 ^ (A + 1) * 2 ^ a = 2 ^ (a + 1) * 2 ^ A := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hL : 2 ^ (A + 1) * (1 + 2 ^ a) = 2 ^ (A + 1) + 2 ^ (A + 1) * 2 ^ a := by ring
    have hR : 2 ^ (a + 1) * (1 + 2 ^ A) = 2 ^ (a + 1) + 2 ^ (a + 1) * 2 ^ A := by ring
    omega
  have hratio : ∀ {b q : ℕ}, b ≤ q → (1 + q) * b ≤ (1 + b) * q := by
    intro b q h
    rw [add_mul, add_mul, one_mul, one_mul, mul_comm q b]
    omega
  have hm1 := hratio h1
  have hm2 := hratio h2
  have hm3 := hratio h3
  have hm4 := hratio h4
  have hm5 := hratio h5
  have h12 := Nat.mul_le_mul hm1 hm2
  have h123 := Nat.mul_le_mul h12 hm3
  have h1234 := Nat.mul_le_mul h123 hm4
  have h12345 := Nat.mul_le_mul h1234 hm5
  have hprod :
      ((1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5)) * (B1 * B2 * B3 * B4 * B5) ≤
      ((1 + B1) * (1 + B2) * (1 + B3) * (1 + B4) * (1 + B5)) * (q1 * q2 * q3 * q4 * q5) := by
    calc ((1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5)) * (B1 * B2 * B3 * B4 * B5)
        = (1 + q1) * B1 * ((1 + q2) * B2) * ((1 + q3) * B3) * ((1 + q4) * B4) * ((1 + q5) * B5) := by
          ring
      _ ≤ (1 + B1) * q1 * ((1 + B2) * q2) * ((1 + B3) * q3) * ((1 + B4) * q4) * ((1 + B5) * q5) :=
          h12345
      _ = ((1 + B1) * (1 + B2) * (1 + B3) * (1 + B4) * (1 + B5)) * (q1 * q2 * q3 * q4 * q5) := by
          ring
  set Q := q1 * q2 * q3 * q4 * q5
  set B := B1 * B2 * B3 * B4 * B5
  set Pq := (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5)
  set PB := (1 + B1) * (1 + B2) * (1 + B3) * (1 + B4) * (1 + B5)
  have hQpos : 0 < Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 hq2) hq3) hq4) hq5
  have hpos : 0 < (1 + 2 ^ a) * Q := Nat.mul_pos (by positivity) hQpos
  have heq' : (1 + 2 ^ a) * Pq = 2 ^ (a + 1) * Q := by
    dsimp only [Pq, Q]
    calc (1 + 2 ^ a) * ((1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5))
        = (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) := by ring
      _ = 2 ^ (a + 1) * q1 * q2 * q3 * q4 * q5 := heq
      _ = 2 ^ (a + 1) * (q1 * q2 * q3 * q4 * q5) := by ring
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (1 + 2 ^ a) * Q * (2 ^ (A + 1) * B)
        = (2 ^ (A + 1) * (1 + 2 ^ a)) * (Q * B) := by ring
    _ ≤ (2 ^ (a + 1) * (1 + 2 ^ A)) * (Q * B) := Nat.mul_le_mul_right _ h2a
    _ = (1 + 2 ^ A) * (2 ^ (a + 1) * Q) * B := by ring
    _ = (1 + 2 ^ A) * ((1 + 2 ^ a) * Pq) * B := by rw [heq']
    _ = (1 + 2 ^ a) * (1 + 2 ^ A) * (Pq * B) := by ring
    _ ≤ (1 + 2 ^ a) * (1 + 2 ^ A) * (PB * Q) := Nat.mul_le_mul_left _ hprod
    _ = (1 + 2 ^ a) * Q * ((1 + 2 ^ A) * PB) := by ring

private theorem upe6_two_pow_le {a q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 : ℕ}
    (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3) (ho4 : Odd q4) (ho5 : Odd q5)
    (heq : (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) =
      2 ^ (a + 1) * q1 * q2 * q3 * q4 * q5)
    (h1 : 2 ^ k1 ∣ 1 + q1) (h2 : 2 ^ k2 ∣ 1 + q2) (h3 : 2 ^ k3 ∣ 1 + q3)
    (h4 : 2 ^ k4 ∣ 1 + q4) (h5 : 2 ^ k5 ∣ 1 + q5) :
    k1 + k2 + k3 + k4 + k5 ≤ a + 1 := by
  have hdvd_prod :
      2 ^ (k1 + k2 + k3 + k4 + k5) ∣
        (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) := by
    rw [pow_add, pow_add, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h4) h5
  have hdvd_rhs :
      2 ^ (k1 + k2 + k3 + k4 + k5) ∣ 2 ^ (a + 1) * (q1 * q2 * q3 * q4 * q5) := by
    have hre : 2 ^ (a + 1) * (q1 * q2 * q3 * q4 * q5) =
        (1 + 2 ^ a) * ((1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5)) := by
      calc 2 ^ (a + 1) * (q1 * q2 * q3 * q4 * q5)
          = 2 ^ (a + 1) * q1 * q2 * q3 * q4 * q5 := by ring
        _ = (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) := heq.symm
        _ = (1 + 2 ^ a) * ((1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5)) := by ring
    rw [hre]
    exact dvd_mul_of_dvd_right hdvd_prod _
  have hodd : Odd (q1 * q2 * q3 * q4 * q5) :=
    (((ho1.mul ho2).mul ho3).mul ho4).mul ho5
  have hcop2 : Nat.Coprime 2 (q1 * q2 * q3 * q4 * q5) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    obtain ⟨m, hm⟩ := hodd
    omega
  have hdvd2 : 2 ^ (k1 + k2 + k3 + k4 + k5) ∣ 2 ^ (a + 1) :=
    (hcop2.pow_left _).dvd_of_dvd_mul_right hdvd_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 hdvd2

private theorem upe6_pow_split {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e = p ∨ p ^ 2 ≤ p ^ e := by
  rcases eq_or_lt_of_le he with rfl | hlt
  · left; simp
  · right; exact Nat.pow_le_pow_right hp.pos (by omega)

private theorem upe6_pow_split3 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e = p ∨ p ^ e = p ^ 2 ∨ p ^ 3 ≤ p ^ e := by
  rcases eq_or_lt_of_le he with rfl | h2
  · left; simp
  · rcases eq_or_lt_of_le (show 2 ≤ e by omega) with rfl | h3
    · right; left; rfl
    · right; right; exact Nat.pow_le_pow_right hp.pos (by omega)

private theorem upe6_odd_two_dvd {q : ℕ} (hq : Odd q) : 2 ^ 1 ∣ 1 + q := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨k + 1, by omega⟩

private theorem upe6_prime_next_3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra h'; interval_cases p; norm_num at hp

private theorem upe6_prime_next_5 {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra h'; interval_cases p; norm_num at hp

private theorem upe6_prime_next_7 {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra h'; interval_cases p <;> norm_num at hp

private theorem upe6_prime_next_11 {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra h'; interval_cases p; norm_num at hp

private theorem upe6_prime_next_13 {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra h'; interval_cases p <;> norm_num at hp

private theorem upe6_prime_next_17 {p : ℕ} (hp : p.Prime) (h : 17 < p) : 19 ≤ p := by
  by_contra h'; interval_cases p; norm_num at hp

private theorem upe6_prime_next_19 {p : ℕ} (hp : p.Prime) (h : 19 < p) : 23 ≤ p := by
  by_contra h'; interval_cases p <;> norm_num at hp

private theorem upe6_prime_next_23 {p : ℕ} (hp : p.Prime) (h : 23 < p) : 29 ≤ p := by
  by_contra h'; interval_cases p <;> norm_num at hp

private theorem upe6_not_three_dvd_pow {p e : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    ¬ 3 ∣ p ^ e := by
  intro h
  have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h
  have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3p
  omega

private theorem upe6_hyperbola_11 {a q5 : ℕ} (ha8 : 8 ≤ a) (h3 : ¬ 3 ∣ q5)
    (heq : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + 11) * (1 + q5) =
      2 ^ (a + 1) * 3 * 5 * 7 * 11 * q5) : False := by
  have hlin : 384 * (1 + 2 ^ a) * (1 + q5) = 385 * 2 ^ a * q5 := by
    have h1 : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + 11) * (1 + q5) =
        6 * (384 * (1 + 2 ^ a) * (1 + q5)) := by ring
    have h2 : 2 ^ (a + 1) * 3 * 5 * 7 * 11 * q5 = 6 * (385 * 2 ^ a * q5) := by
      rw [pow_succ]; ring
    omega
  have ha9 : 9 ≤ a := by
    by_contra hlt
    have ha_eq : a = 8 := by omega
    rw [ha_eq] at hlin
    norm_num at hlin
    omega
  have hq5_ge385 : 385 ≤ q5 := by
    by_contra hlt
    have h1 : 2 ^ a * q5 ≤ 2 ^ a * 384 := Nat.mul_le_mul_left _ (by omega)
    have h2 : 384 * (1 + 2 ^ a) * (1 + q5) =
        384 * (2 ^ a * q5) + 384 * 2 ^ a + 384 * q5 + 384 := by ring
    have h3' : 385 * 2 ^ a * q5 = 384 * (2 ^ a * q5) + 2 ^ a * q5 := by ring
    omega
  have ha_le17 : a ≤ 17 := by
    by_contra hgt
    have h2a_big : 262144 ≤ 2 ^ a := by
      calc 262144 = 2 ^ 18 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2a_big
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq5_ge385
    rw [hm, hk] at hlin
    have hL : 384 * (1 + (262144 + m)) * (1 + (385 + k)) =
        38856180480 + 100663680 * k + 148224 * m + 384 * (m * k) := by ring
    have hR : 385 * (262144 + m) * (385 + k) =
        38856294400 + 100925440 * k + 148225 * m + 385 * (m * k) := by ring
    omega
  interval_cases a
  · norm_num at hlin
    have hq5_val : q5 = 1539 := by omega
    exact h3 (by rw [hq5_val]; norm_num)
  · norm_num at hlin
    have hq5_val : q5 = 615 := by omega
    exact h3 (by rw [hq5_val]; norm_num)
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega

private theorem upe6_hyperbola_13 {a q5 : ℕ} (ha7 : 7 ≤ a) (h3 : ¬ 3 ∣ q5)
    (heq : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + 13) * (1 + q5) =
      2 ^ (a + 1) * 3 * 5 * 7 * 13 * q5) : False := by
  have hlin : 64 * (1 + 2 ^ a) * (1 + q5) = 65 * 2 ^ a * q5 := by
    have h1 : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + 13) * (1 + q5) =
        42 * (64 * (1 + 2 ^ a) * (1 + q5)) := by ring
    have h2 : 2 ^ (a + 1) * 3 * 5 * 7 * 13 * q5 = 42 * (65 * 2 ^ a * q5) := by
      rw [pow_succ]; ring
    omega
  have hq5_ge65 : 65 ≤ q5 := by
    by_contra hlt
    have h1 : 2 ^ a * q5 ≤ 2 ^ a * 64 := Nat.mul_le_mul_left _ (by omega)
    have h2 : 64 * (1 + 2 ^ a) * (1 + q5) =
        64 * (2 ^ a * q5) + 64 * 2 ^ a + 64 * q5 + 64 := by ring
    have h3' : 65 * 2 ^ a * q5 = 64 * (2 ^ a * q5) + 2 ^ a * q5 := by ring
    omega
  have ha_le12 : a ≤ 12 := by
    by_contra hgt
    have h2a_big : 8192 ≤ 2 ^ a := by
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2a_big
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq5_ge65
    rw [hm, hk] at hlin
    have hL : 64 * (1 + (8192 + m)) * (1 + (65 + k)) =
        34607232 + 524352 * k + 4224 * m + 64 * (m * k) := by ring
    have hR : 65 * (8192 + m) * (65 + k) =
        34611200 + 532480 * k + 4225 * m + 65 * (m * k) := by ring
    omega
  interval_cases a
  · norm_num at hlin
    have hq5_val : q5 = 129 := by omega
    exact h3 (by rw [hq5_val]; norm_num)
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega
  · norm_num at hlin; omega

private theorem upe6_case_p3_7 {a p4 p5 e4 e5 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_ge11 : 11 ≤ p4) (hlt45 : p4 < p5)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (ho4 : Odd (p4 ^ e4)) (ho5 : Odd (p5 ^ e5))
    (ha7 : 7 ≤ a)
    (heq : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + p4 ^ e4) * (1 + p5 ^ e5) =
      2 ^ (a + 1) * 3 * 5 * 7 * (p4 ^ e4) * (p5 ^ e5))
    (hmem : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p4 ^ e4 →
      r = 3 ∨ r = 5 ∨ r = 7 ∨ r = p4 ∨ r = p5) : False := by
  set q4 := p4 ^ e4
  set q5 := p5 ^ e5
  have hq4_ge : p4 ≤ q4 := Nat.le_self_pow (by omega) p4
  have hq5_ge : p5 ≤ q5 := Nat.le_self_pow (by omega) p5
  have hq4_pos : 0 < q4 := by omega
  have hq5_pos : 0 < q5 := by omega
  have hd2_1 : 2 ^ 2 ∣ 1 + 3 := by norm_num
  have hd2_2 : 2 ^ 1 ∣ 1 + 5 := by norm_num
  have hd2_3 : 2 ^ 3 ∣ 1 + 7 := by norm_num
  have hd2_5 : 2 ^ 1 ∣ 1 + q5 := upe6_odd_two_dvd ho5
  have hp4_cases : p4 = 11 ∨ p4 = 13 ∨ p4 = 17 ∨ p4 = 19 := by
    by_contra hne
    push Not at hne
    have h4_13 : 13 ≤ p4 := upe6_prime_next_11 hp4 (by omega)
    have h4_17 : 17 ≤ p4 := upe6_prime_next_13 hp4 (by omega)
    have h4_19 : 19 ≤ p4 := upe6_prime_next_17 hp4 (by omega)
    have h4_23 : 23 ≤ p4 := upe6_prime_next_19 hp4 (by omega)
    have h5_29 : 29 ≤ p5 := upe6_prime_next_23 hp5 (by omega)
    have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
      (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7)
      (by omega : 23 ≤ q4) (by omega : 29 ≤ q5)
    norm_num at hb
  rcases hp4_cases with hp4_eq11 | hp4_eq13 | hp4_eq17 | hp4_eq19
  · -- Subcase p4 = 11
    have hp5_ge13 : 13 ≤ p5 := upe6_prime_next_11 hp5 (by omega)
    rcases upe6_pow_split3 hp4 he4 with hq4_11 | hq4_121 | hq4_cube
    · have hq4_eq : q4 = 11 := by change p4 ^ e4 = 11; omega
      have hd2_4 : 2 ^ 2 ∣ 1 + q4 := by rw [hq4_eq]; norm_num
      have ha8 : 8 ≤ a := by
        have := upe6_two_pow_le (by decide) (by decide) (by decide) ho4 ho5 heq
          hd2_1 hd2_2 hd2_3 hd2_4 hd2_5
        omega
      rw [hq4_eq] at heq
      exact upe6_hyperbola_11 ha8 (upe6_not_three_dvd_pow hp5 (by omega)) heq
    · have hq4_eq : q4 = 121 := by
        have : p4 ^ 2 = 121 := by rw [hp4_eq11]; norm_num
        change p4 ^ e4 = 121; omega
      have h61_dvd : 61 ∣ 1 + q4 := by rw [hq4_eq]; norm_num
      have h61_mem := hmem 61 (by norm_num) (by omega) h61_dvd
      have hp5_eq61 : p5 = 61 := by omega
      have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
        (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7)
        (by omega : 121 ≤ q4) (by omega : 61 ≤ q5)
      norm_num at hb
    · have h4 : 1331 ≤ q4 := by
        have : p4 ^ 3 = 1331 := by rw [hp4_eq11]; norm_num
        change 1331 ≤ p4 ^ e4; omega
      have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
        (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7) h4 (by omega : 13 ≤ q5)
      norm_num at hb
  · -- Subcase p4 = 13
    have hp5_ge17 : 17 ≤ p5 := upe6_prime_next_13 hp5 (by omega)
    have hq4_eq13 : q4 = 13 := by
      rcases upe6_pow_split hp4 he4 with h | h
      · change p4 ^ e4 = 13; omega
      · have h4 : 169 ≤ q4 := by
          have : p4 ^ 2 = 169 := by rw [hp4_eq13]; norm_num
          change 169 ≤ p4 ^ e4; omega
        have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
          (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7) h4 (by omega : 17 ≤ q5)
        norm_num at hb
    rw [hq4_eq13] at heq
    exact upe6_hyperbola_13 ha7 (upe6_not_three_dvd_pow hp5 (by omega)) heq
  · -- Subcase p4 = 17
    have hp5_ge19 : 19 ≤ p5 := upe6_prime_next_17 hp5 (by omega)
    have hq4_eq17 : q4 = 17 := by
      rcases upe6_pow_split hp4 he4 with h | h
      · change p4 ^ e4 = 17; omega
      · have h4 : 289 ≤ q4 := by
          have : p4 ^ 2 = 289 := by rw [hp4_eq17]; norm_num
          change 289 ≤ p4 ^ e4; omega
        have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
          (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7) h4 (by omega : 19 ≤ q5)
        norm_num at hb
    rw [hq4_eq17] at heq
    have h9_dvd : 9 ∣ 2 ^ (a + 1) * 3 * 5 * 7 * 17 * q5 := by
      rw [← heq]
      exact ⟨(1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * 2 * (1 + q5), by ring⟩
    have h3_dvd_rest : 3 ∣ 2 ^ (a + 1) * 5 * 7 * 17 * q5 := by
      have hre : 2 ^ (a + 1) * 3 * 5 * 7 * 17 * q5 = 3 * (2 ^ (a + 1) * 5 * 7 * 17 * q5) := by
        ring
      rw [hre, show (9 : ℕ) = 3 * 3 by norm_num] at h9_dvd
      exact (mul_dvd_mul_iff_left (by omega)).1 h9_dvd
    have h3p := Nat.prime_three
    have h3_q5 : 3 ∣ q5 := by
      rcases h3p.dvd_mul.1 h3_dvd_rest with hleft | hq5
      · rcases h3p.dvd_mul.1 hleft with hleft | h17
        · rcases h3p.dvd_mul.1 hleft with hleft | h7
          · rcases h3p.dvd_mul.1 hleft with h2a | h5
            · exact absurd (h3p.dvd_of_dvd_pow h2a) (by norm_num)
            · norm_num at h5
          · norm_num at h7
        · norm_num at h17
      · exact hq5
    exact upe6_not_three_dvd_pow hp5 (by omega) h3_q5
  · -- Subcase p4 = 19
    have hp5_ge23 : 23 ≤ p5 := upe6_prime_next_19 hp5 (by omega)
    have hq4_eq19 : q4 = 19 := by
      rcases upe6_pow_split hp4 he4 with h | h
      · change p4 ^ e4 = 19; omega
      · have h4 : 361 ≤ q4 := by
          have : p4 ^ 2 = 361 := by rw [hp4_eq19]; norm_num
          change 361 ≤ p4 ^ e4; omega
        have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha7
          (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7) h4 (by omega : 23 ≤ q5)
        norm_num at hb
    have hd2_4 : 2 ^ 2 ∣ 1 + q4 := by rw [hq4_eq19]; norm_num
    have ha8 : 8 ≤ a := by
      have := upe6_two_pow_le (by decide) (by decide) (by decide) ho4 ho5 heq
        hd2_1 hd2_2 hd2_3 hd2_4 hd2_5
      omega
    have hp5_eq23 : p5 = 23 := by
      by_contra hne
      have h5 : 29 ≤ p5 := upe6_prime_next_23 hp5 (by omega)
      have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha8
        (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7)
        (by omega : 19 ≤ q4) (by omega : 29 ≤ q5)
      norm_num at hb
    rcases upe6_pow_split hp5 he5 with hq5_23 | hq5_sq
    · have hq5_eq : q5 = 23 := by change p5 ^ e5 = 23; omega
      rw [hq4_eq19, hq5_eq, pow_succ] at heq
      have hL : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 7) * (1 + 19) * (1 + 23) =
          92160 + 92160 * 2 ^ a := by ring
      have hR : 2 ^ a * 2 * 3 * 5 * 7 * 19 * 23 = 91770 * 2 ^ a := by ring
      omega
    · have h5 : 529 ≤ q5 := by
        have : p5 ^ 2 = 529 := by rw [hp5_eq23]; norm_num
        change 529 ≤ p5 ^ e5; omega
      have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha8
        (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 7 ≤ 7) (by omega : 19 ≤ q4) h5
      norm_num at hb

private theorem upe6_case_p3_11 {a p4 p5 e4 e5 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_ge13 : 13 ≤ p4) (hlt45 : p4 < p5)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (ha6 : 6 ≤ a)
    (heq : (1 + 2 ^ a) * (1 + 3) * (1 + 5) * (1 + 11) * (1 + p4 ^ e4) * (1 + p5 ^ e5) =
      2 ^ (a + 1) * 3 * 5 * 11 * (p4 ^ e4) * (p5 ^ e5))
    (hmem : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p4 ^ e4 →
      r = 3 ∨ r = 5 ∨ r = 11 ∨ r = p4 ∨ r = p5) : False := by
  set q4 := p4 ^ e4
  set q5 := p5 ^ e5
  have hq4_ge : p4 ≤ q4 := Nat.le_self_pow (by omega) p4
  have hq5_ge : p5 ≤ q5 := Nat.le_self_pow (by omega) p5
  have hq4_pos : 0 < q4 := by omega
  have hq5_pos : 0 < q5 := by omega
  have hp4_eq13 : p4 = 13 := by
    by_contra hne
    have h4 : 17 ≤ p4 := upe6_prime_next_13 hp4 (by omega)
    have h5 : 19 ≤ p5 := upe6_prime_next_17 hp5 (by omega)
    have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha6
      (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 11 ≤ 11)
      (by omega : 17 ≤ q4) (by omega : 19 ≤ q5)
    norm_num at hb
  have hp5_ge17 : 17 ≤ p5 := upe6_prime_next_13 hp5 (by omega)
  have hq4_eq13 : q4 = 13 := by
    rcases upe6_pow_split hp4 he4 with h | h
    · change p4 ^ e4 = 13; omega
    · have h4 : 169 ≤ q4 := by
        have : p4 ^ 2 = 169 := by rw [hp4_eq13]; norm_num
        change 169 ≤ p4 ^ e4; omega
      have hb := upe6_master_bound (by omega) (by omega) (by omega) hq4_pos hq5_pos heq ha6
        (by omega : 3 ≤ 3) (by omega : 5 ≤ 5) (by omega : 11 ≤ 11) h4 (by omega : 17 ≤ q5)
      norm_num at hb
  have h7_dvd : 7 ∣ 1 + q4 := by rw [hq4_eq13]; norm_num
  have h7_mem := hmem 7 (by norm_num) (by omega) h7_dvd
  omega

private theorem upe6_no_six :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 6 := by
  intro n hn hc
  have hform := upe6_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  -- Step 1: 2 must divide n
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    have hdvd_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp' := Nat.mem_primeFactors.1 hp
      have hne : p ≠ 2 := fun h => h2not (h ▸ hp)
      have hodd : Odd (p ^ n.factorization p) := (hp'.1.odd_of_ne_two hne).pow
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have hdvd_prod : ∏ _p ∈ n.primeFactors, (2 : ℕ) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
    rw [Finset.prod_const, hc, hform] at hdvd_prod
    have h2n : 2 ∣ n := by
      obtain ⟨k, hk⟩ := hdvd_prod
      exact ⟨16 * k, by omega⟩
    exact h2not (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2n, hn.2.ne'⟩)
  -- Step 2: Order the 5 odd primes p1 < p2 < p3 < p4 < p5
  set S := n.primeFactors.erase 2 with hSdef
  have hScard : S.card = 5 := by
    rw [hSdef, Finset.card_erase_of_mem h2mem, hc]
  let emb := S.orderEmbOfFin hScard
  set p1 := emb 0
  set p2 := emb 1
  set p3 := emb 2
  set p4 := emb 3
  set p5 := emb 4
  have hmemS : ∀ i : Fin 5, emb i ∈ S := fun i => Finset.orderEmbOfFin_mem S hScard i
  have hmem_pf : ∀ i : Fin 5, emb i ∈ n.primeFactors := fun i =>
    Finset.mem_of_mem_erase (hmemS i)
  have hne2 : ∀ i : Fin 5, emb i ≠ 2 := fun i => (Finset.mem_erase.1 (hmemS i)).1
  have hprime : ∀ i : Fin 5, (emb i).Prime := fun i =>
    (Nat.mem_primeFactors.1 (hmem_pf i)).1
  have hp1 : p1.Prime := hprime 0
  have hp2 : p2.Prime := hprime 1
  have hp3 : p3.Prime := hprime 2
  have hp4 : p4.Prime := hprime 3
  have hp5 : p5.Prime := hprime 4
  have hlt12 : p1 < p2 := emb.strictMono (by decide)
  have hlt23 : p2 < p3 := emb.strictMono (by decide)
  have hlt34 : p3 < p4 := emb.strictMono (by decide)
  have hlt45 : p4 < p5 := emb.strictMono (by decide)
  have hp1_ge3 : 3 ≤ p1 := by
    have := hp1.two_le
    have := hne2 0
    omega
  set a := n.factorization 2
  set e1 := n.factorization p1
  set e2 := n.factorization p2
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set q1 := p1 ^ e1
  set q2 := p2 ^ e2
  set q3 := p3 ^ e3
  set q4 := p4 ^ e4
  set q5 := p5 ^ e5
  have he1 : 1 ≤ e1 := Nat.one_le_iff_ne_zero.2 (upe6_fact_ne n p1 (hmem_pf 0))
  have he2 : 1 ≤ e2 := Nat.one_le_iff_ne_zero.2 (upe6_fact_ne n p2 (hmem_pf 1))
  have he3 : 1 ≤ e3 := Nat.one_le_iff_ne_zero.2 (upe6_fact_ne n p3 (hmem_pf 2))
  have he4 : 1 ≤ e4 := Nat.one_le_iff_ne_zero.2 (upe6_fact_ne n p4 (hmem_pf 3))
  have he5 : 1 ≤ e5 := Nat.one_le_iff_ne_zero.2 (upe6_fact_ne n p5 (hmem_pf 4))
  have hq1_ge : p1 ≤ q1 := Nat.le_self_pow (by omega) p1
  have hq2_ge : p2 ≤ q2 := Nat.le_self_pow (by omega) p2
  have hq3_ge : p3 ≤ q3 := Nat.le_self_pow (by omega) p3
  have hq4_ge : p4 ≤ q4 := Nat.le_self_pow (by omega) p4
  have hq5_ge : p5 ≤ q5 := Nat.le_self_pow (by omega) p5
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  have hq5_pos : 0 < q5 := by omega
  have ho1 : Odd q1 := (hp1.odd_of_ne_two (hne2 0)).pow
  have ho2 : Odd q2 := (hp2.odd_of_ne_two (hne2 1)).pow
  have ho3 : Odd q3 := (hp3.odd_of_ne_two (hne2 2)).pow
  have ho4 : Odd q4 := (hp4.odd_of_ne_two (hne2 3)).pow
  have ho5 : Odd q5 := (hp5.odd_of_ne_two (hne2 4)).pow
  have hd2_1 : 2 ^ 1 ∣ 1 + q1 := upe6_odd_two_dvd ho1
  have hd2_2 : 2 ^ 1 ∣ 1 + q2 := upe6_odd_two_dvd ho2
  have hd2_3 : 2 ^ 1 ∣ 1 + q3 := upe6_odd_two_dvd ho3
  have hd2_4 : 2 ^ 1 ∣ 1 + q4 := upe6_odd_two_dvd ho4
  have hd2_5 : 2 ^ 1 ∣ 1 + q5 := upe6_odd_two_dvd ho5
  -- Expand both products over n.primeFactors
  have hprod_expand : ∀ F : ℕ → ℕ,
      ∏ p ∈ n.primeFactors, F p = F 2 * F p1 * F p2 * F p3 * F p4 * F p5 := by
    intro F
    rw [← Finset.mul_prod_erase n.primeFactors F h2mem]
    have hSprod : ∏ p ∈ S, F p = ∏ i : Fin 5, F (emb i) := by
      calc ∏ p ∈ S, F p
          = ∏ p ∈ Finset.univ.image emb, F p := by rw [Finset.image_orderEmbOfFin_univ]
        _ = ∏ i : Fin 5, F (emb i) :=
            Finset.prod_image (fun i _ j _ hij => emb.injective hij)
    rw [hSprod, Fin.prod_univ_five]
    ring
  have hn_eq : n = 2 ^ a * q1 * q2 * q3 * q4 * q5 := by
    have h := hprod_expand (fun p => p ^ n.factorization p)
    rw [hnp] at h
    exact h
  have hprod_eq : (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) = 2 * n := by
    have h := hprod_expand (fun p => 1 + p ^ n.factorization p)
    rw [hform] at h
    exact h.symm
  have heq : (1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q4) * (1 + q5) =
      2 ^ (a + 1) * q1 * q2 * q3 * q4 * q5 := by
    rw [hprod_eq, hn_eq, pow_succ]
    ring
  have hodd_prime_mem : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q4 →
      r = p1 ∨ r = p2 ∨ r = p3 ∨ r = p4 ∨ r = p5 := by
    intro r hr hr2 hrq4
    have hr2n : r ∣ 2 * n := by
      rw [← hprod_eq]
      exact dvd_trans hrq4 ⟨(1 + 2 ^ a) * (1 + q1) * (1 + q2) * (1 + q3) * (1 + q5), by ring⟩
    have hrn : r ∣ n := by
      rcases hr.dvd_mul.1 hr2n with hr_two | hrn
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 hr_two) hr2
      · exact hrn
    have hrS : r ∈ S :=
      Finset.mem_erase.2 ⟨hr2, Nat.mem_primeFactors.2 ⟨hr, hrn, hn.2.ne'⟩⟩
    rw [← Finset.image_orderEmbOfFin_univ S hScard] at hrS
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hrS
    fin_cases i
    · left; exact hi.symm
    · right; left; exact hi.symm
    · right; right; left; exact hi.symm
    · right; right; right; left; exact hi.symm
    · right; right; right; right; exact hi.symm
  -- Step A: a >= 4, p1 = 3, q1 = 3
  have ha4 : 4 ≤ a := by
    have := upe6_two_pow_le ho1 ho2 ho3 ho4 ho5 heq hd2_1 hd2_2 hd2_3 hd2_4 hd2_5
    omega
  have hp1_eq3 : p1 = 3 := by
    by_contra hne
    have h1 : 5 ≤ p1 := upe6_prime_next_3 hp1 (by omega)
    have h2 : 7 ≤ p2 := upe6_prime_next_5 hp2 (by omega)
    have h3 : 11 ≤ p3 := upe6_prime_next_7 hp3 (by omega)
    have h4 : 13 ≤ p4 := upe6_prime_next_11 hp4 (by omega)
    have h5 : 17 ≤ p5 := upe6_prime_next_13 hp5 (by omega)
    have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha4
      (by omega : 5 ≤ q1) (by omega : 7 ≤ q2) (by omega : 11 ≤ q3)
      (by omega : 13 ≤ q4) (by omega : 17 ≤ q5)
    norm_num at hb
  have hp2_ge5 : 5 ≤ p2 := upe6_prime_next_3 hp2 (by omega)
  have hq1_eq3 : q1 = 3 := by
    rcases upe6_pow_split hp1 he1 with h | h
    · change p1 ^ e1 = 3; omega
    · have h1 : 9 ≤ q1 := by
        have : p1 ^ 2 = 9 := by rw [hp1_eq3]; norm_num
        change 9 ≤ p1 ^ e1; omega
      have h3 : 7 ≤ p3 := upe6_prime_next_5 hp3 (by omega)
      have h4 : 11 ≤ p4 := upe6_prime_next_7 hp4 (by omega)
      have h5 : 13 ≤ p5 := upe6_prime_next_11 hp5 (by omega)
      have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha4
        h1 (by omega : 5 ≤ q2) (by omega : 7 ≤ q3) (by omega : 11 ≤ q4) (by omega : 13 ≤ q5)
      norm_num at hb
  -- Step B: a >= 5, p2 = 5, q2 = 5
  have hd2_1_4 : 2 ^ 2 ∣ 1 + q1 := by rw [hq1_eq3]; norm_num
  have ha5 : 5 ≤ a := by
    have := upe6_two_pow_le ho1 ho2 ho3 ho4 ho5 heq hd2_1_4 hd2_2 hd2_3 hd2_4 hd2_5
    omega
  have hp2_eq5 : p2 = 5 := by
    by_contra hne
    have h2 : 7 ≤ p2 := upe6_prime_next_5 hp2 (by omega)
    have h3 : 11 ≤ p3 := upe6_prime_next_7 hp3 (by omega)
    have h4 : 13 ≤ p4 := upe6_prime_next_11 hp4 (by omega)
    have h5 : 17 ≤ p5 := upe6_prime_next_13 hp5 (by omega)
    have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha5
      (by omega : 3 ≤ q1) (by omega : 7 ≤ q2) (by omega : 11 ≤ q3)
      (by omega : 13 ≤ q4) (by omega : 17 ≤ q5)
    norm_num at hb
  have hp3_ge7 : 7 ≤ p3 := upe6_prime_next_5 hp3 (by omega)
  have hq2_eq5 : q2 = 5 := by
    rcases upe6_pow_split hp2 he2 with h | h
    · change p2 ^ e2 = 5; omega
    · have h2 : 25 ≤ q2 := by
        have : p2 ^ 2 = 25 := by rw [hp2_eq5]; norm_num
        change 25 ≤ p2 ^ e2; omega
      have h4 : 11 ≤ p4 := upe6_prime_next_7 hp4 (by omega)
      have h5 : 13 ≤ p5 := upe6_prime_next_11 hp5 (by omega)
      have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha5
        (by omega : 3 ≤ q1) h2 (by omega : 7 ≤ q3) (by omega : 11 ≤ q4) (by omega : 13 ≤ q5)
      norm_num at hb
  -- Step C: p3 in {7, 11}
  have hp3_cases : p3 = 7 ∨ p3 = 11 := by
    by_contra hne
    push Not at hne
    have h3_11 : 11 ≤ p3 := upe6_prime_next_7 hp3 (by omega)
    have h3 : 13 ≤ p3 := upe6_prime_next_11 hp3 (by omega)
    have h4 : 17 ≤ p4 := upe6_prime_next_13 hp4 (by omega)
    have h5 : 19 ≤ p5 := upe6_prime_next_17 hp5 (by omega)
    have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha5
      (by omega : 3 ≤ q1) (by omega : 5 ≤ q2) (by omega : 13 ≤ q3)
      (by omega : 17 ≤ q4) (by omega : 19 ≤ q5)
    norm_num at hb
  rcases hp3_cases with hp3_eq7 | hp3_eq11
  · -- Case C2: p3 = 7
    have hp4_ge11 : 11 ≤ p4 := upe6_prime_next_7 hp4 (by omega)
    have hq3_eq7 : q3 = 7 := by
      rcases upe6_pow_split hp3 he3 with h | h
      · change p3 ^ e3 = 7; omega
      · have h3 : 49 ≤ q3 := by
          have : p3 ^ 2 = 49 := by rw [hp3_eq7]; norm_num
          change 49 ≤ p3 ^ e3; omega
        have h5 : 13 ≤ p5 := upe6_prime_next_11 hp5 (by omega)
        have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha5
          (by omega : 3 ≤ q1) (by omega : 5 ≤ q2) h3 (by omega : 11 ≤ q4) (by omega : 13 ≤ q5)
        norm_num at hb
    have hd2_3_8 : 2 ^ 3 ∣ 1 + q3 := by rw [hq3_eq7]; norm_num
    have ha7 : 7 ≤ a := by
      have := upe6_two_pow_le ho1 ho2 ho3 ho4 ho5 heq hd2_1_4 hd2_2 hd2_3_8 hd2_4 hd2_5
      omega
    rw [hq1_eq3, hq2_eq5, hq3_eq7] at heq
    rw [hp1_eq3, hp2_eq5, hp3_eq7] at hodd_prime_mem
    exact upe6_case_p3_7 hp4 hp5 hp4_ge11 hlt45 he4 he5 ho4 ho5 ha7 heq hodd_prime_mem
  · -- Case C1: p3 = 11
    have hp4_ge13 : 13 ≤ p4 := upe6_prime_next_11 hp4 (by omega)
    have hq3_eq11 : q3 = 11 := by
      rcases upe6_pow_split hp3 he3 with h | h
      · change p3 ^ e3 = 11; omega
      · have h3 : 121 ≤ q3 := by
          have : p3 ^ 2 = 121 := by rw [hp3_eq11]; norm_num
          change 121 ≤ p3 ^ e3; omega
        have h5 : 17 ≤ p5 := upe6_prime_next_13 hp5 (by omega)
        have hb := upe6_master_bound hq1_pos hq2_pos hq3_pos hq4_pos hq5_pos heq ha5
          (by omega : 3 ≤ q1) (by omega : 5 ≤ q2) h3 (by omega : 13 ≤ q4) (by omega : 17 ≤ q5)
        norm_num at hb
    have hd2_3_4 : 2 ^ 2 ∣ 1 + q3 := by rw [hq3_eq11]; norm_num
    have ha6 : 6 ≤ a := by
      have := upe6_two_pow_le ho1 ho2 ho3 ho4 ho5 heq hd2_1_4 hd2_2 hd2_3_4 hd2_4 hd2_5
      omega
    rw [hq1_eq3, hq2_eq5, hq3_eq11] at heq
    rw [hp1_eq3, hp2_eq5, hp3_eq11] at hodd_prime_mem
    exact upe6_case_p3_11 hp4 hp5 hp4_ge13 hlt45 he4 he5 ha6 heq hodd_prime_mem

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Helpers.upe6_no_six
