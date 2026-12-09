import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1

/-!
# Vacuity of odd primitive abundant numbers below 10^21 with 10 prime factors and 315 | n

Any odd primitive abundant number n < 10^21 with 10 distinct prime factors and 9 | n, 5 | n, 7 | n
has 7 additional primes p4 < p5 < p6 < p7 < p8 < p9 < p10 coprime to 315.
The proper divisor d = 315 * Q (where Q = p4 * p5 * p6 * p7 * p8 * p9) must be deficient, so
  104 * prod_{i=4}^9 (p_i + 1) < 105 * Q,
giving 104 * sum_{i=4}^9 (Q / p_i) < Q.
By AM-GM on the 6 terms Q / p_i,
  624^6 * Q^5 = (6 * 104)^6 * prod (Q / p_i) <= (104 * sum (Q / p_i))^6 < Q^6,
so 624^6 < Q < p10^6, hence 624 < p10 and 315 * 624^7 < 315 * Q * p10 <= n < 10^21, contradiction.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H1
-- Credit: @para1lel

namespace Erdos470Card10Div315

open Finset ArithmeticFunction

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma sigma_315 : sigma 1 315 = 624 := by
  rw [show (315 : ℕ) = 3 ^ 2 * (5 * 7) by norm_num,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_prime (by decide : Nat.Prime 5),
    sigma_one_prime (by decide : Nat.Prime 7)]
  decide

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm3 (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : 0 ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) := by
    positivity
  have h2 : 0 ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2 := by
    positivity
  linarith

private lemma amgm6 (a b c d e f : ℕ) :
    46656 * (a * b * c * d * e * f) ≤ (a + b + c + d + e + f) ^ 6 := by
  have h2 := amgm2 (a + b + c) (d + e + f)
  have h2c : (4 * ((a + b + c) * (d + e + f))) ^ 3 ≤ ((a + b + c + (d + e + f)) ^ 2) ^ 3 :=
    Nat.pow_le_pow_left h2 3
  have h3a := amgm3 a b c
  have h3b := amgm3 d e f
  have hmul : (27 * (a * b * c)) * (27 * (d * e * f)) ≤ (a + b + c) ^ 3 * (d + e + f) ^ 3 :=
    Nat.mul_le_mul h3a h3b
  have h64 := Nat.mul_le_mul_left 64 hmul
  calc 46656 * (a * b * c * d * e * f)
      = 64 * ((27 * (a * b * c)) * (27 * (d * e * f))) := by ring
    _ ≤ 64 * ((a + b + c) ^ 3 * (d + e + f) ^ 3) := h64
    _ = (4 * ((a + b + c) * (d + e + f))) ^ 3 := by ring
    _ ≤ ((a + b + c + (d + e + f)) ^ 2) ^ 3 := h2c
    _ = (a + b + c + d + e + f) ^ 6 := by ring

private lemma prod_add_one_ge (a b c d e f : ℕ) :
    a * b * c * d * e * f +
      (b * c * d * e * f + a * c * d * e * f + a * b * d * e * f +
       a * b * c * e * f + a * b * c * d * f + a * b * c * d * e) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1) := by
  have h : (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1) =
      a * b * c * d * e * f +
      (b * c * d * e * f + a * c * d * e * f + a * b * d * e * f +
       a * b * c * e * f + a * b * c * d * f + a * b * c * d * e) +
      (c * d * e * f + b * d * e * f + b * c * e * f + b * c * d * f + b * c * d * e +
       a * d * e * f + a * c * e * f + a * c * d * f + a * c * d * e +
       a * b * e * f + a * b * d * f + a * b * d * e +
       a * b * c * f + a * b * c * e + a * b * c * d +
       d * e * f + c * e * f + c * d * f + c * d * e +
       b * e * f + b * d * f + b * d * e + b * c * f + b * c * e + b * c * d +
       a * e * f + a * d * f + a * d * e + a * c * f + a * c * e + a * c * d +
       a * b * f + a * b * e + a * b * d + a * b * c +
       e * f + d * f + d * e + c * f + c * e + c * d +
       b * f + b * e + b * d + b * c + a * f + a * e + a * d + a * c + a * b +
       a + b + c + d + e + f + 1) := by ring
  rw [h]
  exact Nat.le_add_right _ _

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 10) (h9 : 9 ∣ n)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) : n.Pseudoperfect := by
  exfalso
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hsub357 : ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp7, h7, hn0⟩
  set rem := n.primeFactors \ {3, 5, 7}
  have hrem_card : rem.card = 7 := by
    have h1 : rem.card = n.primeFactors.card - ({3, 5, 7} : Finset ℕ).card := by
      dsimp [rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub357]
    have h2 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
    omega
  set ps := rem.sort (· ≤ ·)
  have hps_len : ps.length = 7 := by simpa [ps, Finset.length_sort] using hrem_card
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort rem)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
    intro p hp
    have hrm : p ∈ rem := (Finset.mem_sort (· ≤ ·)).mp hp
    rw [Finset.mem_sdiff] at hrm
    have hpr := Nat.prime_of_mem_primeFactors hrm.1
    have hdvd := Nat.dvd_of_mem_primeFactors hrm.1
    have hnot : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
      have h := hrm.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    exact ⟨hpr, hdvd, hnot.1, hnot.2.1, hnot.2.2⟩
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, hps_eq⟩ :
      ∃ p4 p5 p6 p7 p8 p9 p10, ps = [p4, p5, p6, p7, p8, p9, p10] := by
    rcases ps with _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p4, p5, p6, p7, p8, p9, p10, rfl⟩
  rw [hps_eq] at hps_pw hps_mem
  have hm4 := hps_mem p4 (by simp)
  have hm5 := hps_mem p5 (by simp)
  have hm6 := hps_mem p6 (by simp)
  have hm7 := hps_mem p7 (by simp)
  have hm8 := hps_mem p8 (by simp)
  have hm9 := hps_mem p9 (by simp)
  have hm10 := hps_mem p10 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp hps_pw).1 p5 (by simp)
  have hlt46 : p4 < p6 := (List.pairwise_cons.mp hps_pw).1 p6 (by simp)
  have hlt47 : p4 < p7 := (List.pairwise_cons.mp hps_pw).1 p7 (by simp)
  have hlt48 : p4 < p8 := (List.pairwise_cons.mp hps_pw).1 p8 (by simp)
  have hlt49 : p4 < p9 := (List.pairwise_cons.mp hps_pw).1 p9 (by simp)
  have hlt40 : p4 < p10 := (List.pairwise_cons.mp hps_pw).1 p10 (by simp)
  have hpw5 := (List.pairwise_cons.mp hps_pw).2
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp hpw5).1 p6 (by simp)
  have hlt57 : p5 < p7 := (List.pairwise_cons.mp hpw5).1 p7 (by simp)
  have hlt58 : p5 < p8 := (List.pairwise_cons.mp hpw5).1 p8 (by simp)
  have hlt59 : p5 < p9 := (List.pairwise_cons.mp hpw5).1 p9 (by simp)
  have hlt50 : p5 < p10 := (List.pairwise_cons.mp hpw5).1 p10 (by simp)
  have hpw6 := (List.pairwise_cons.mp hpw5).2
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp hpw6).1 p7 (by simp)
  have hlt68 : p6 < p8 := (List.pairwise_cons.mp hpw6).1 p8 (by simp)
  have hlt69 : p6 < p9 := (List.pairwise_cons.mp hpw6).1 p9 (by simp)
  have hlt60 : p6 < p10 := (List.pairwise_cons.mp hpw6).1 p10 (by simp)
  have hpw7 := (List.pairwise_cons.mp hpw6).2
  have hlt78 : p7 < p8 := (List.pairwise_cons.mp hpw7).1 p8 (by simp)
  have hlt79 : p7 < p9 := (List.pairwise_cons.mp hpw7).1 p9 (by simp)
  have hlt70 : p7 < p10 := (List.pairwise_cons.mp hpw7).1 p10 (by simp)
  have hpw8 := (List.pairwise_cons.mp hpw7).2
  have hlt89 : p8 < p9 := (List.pairwise_cons.mp hpw8).1 p9 (by simp)
  have hlt80 : p8 < p10 := (List.pairwise_cons.mp hpw8).1 p10 (by simp)
  have hpw9 := (List.pairwise_cons.mp hpw8).2
  have hlt90 : p9 < p10 := (List.pairwise_cons.mp hpw9).1 p10 (by simp)
  have hcop315 : ∀ p, p.Prime → p ≠ 3 → p ≠ 5 → p ≠ 7 → Nat.Coprime 315 p := by
    intro p hpr hne3 hne5 hne7
    rw [show (315 : ℕ) = 3 ^ 2 * (5 * 7) by norm_num]
    exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hpr).mpr hne3.symm).pow_left 2)
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp5 hpr).mpr hne5.symm)
        ((Nat.coprime_primes hp7 hpr).mpr hne7.symm))
  have h315_dvd : 315 ∣ n := by
    have h45 : 45 ∣ n := (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5
    exact (by decide : Nat.Coprime 45 7).mul_dvd_of_dvd_of_dvd h45 h7
  have hc4 := hcop315 p4 hm4.1 hm4.2.2.1 hm4.2.2.2.1 hm4.2.2.2.2
  have hc5 := hcop315 p5 hm5.1 hm5.2.2.1 hm5.2.2.2.1 hm5.2.2.2.2
  have hc6 := hcop315 p6 hm6.1 hm6.2.2.1 hm6.2.2.2.1 hm6.2.2.2.2
  have hc7 := hcop315 p7 hm7.1 hm7.2.2.1 hm7.2.2.2.1 hm7.2.2.2.2
  have hc8 := hcop315 p8 hm8.1 hm8.2.2.1 hm8.2.2.2.1 hm8.2.2.2.2
  have hc9 := hcop315 p9 hm9.1 hm9.2.2.1 hm9.2.2.2.1 hm9.2.2.2.2
  have hc10 := hcop315 p10 hm10.1 hm10.2.2.1 hm10.2.2.2.1 hm10.2.2.2.2
  have hcp : ∀ a b, a.Prime → b.Prime → a < b → Nat.Coprime a b :=
    fun a b ha' hb' hlt => (Nat.coprime_primes ha' hb').mpr (ne_of_lt hlt)
  have hd4 : 315 * p4 ∣ n := hc4.mul_dvd_of_dvd_of_dvd h315_dvd hm4.2.1
  have hc5' : Nat.Coprime (315 * p4) p5 := Nat.Coprime.mul_left hc5 (hcp p4 p5 hm4.1 hm5.1 hlt45)
  have hd5 : 315 * p4 * p5 ∣ n := hc5'.mul_dvd_of_dvd_of_dvd hd4 hm5.2.1
  have hc6' : Nat.Coprime (315 * p4 * p5) p6 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hc6 (hcp p4 p6 hm4.1 hm6.1 hlt46)) (hcp p5 p6 hm5.1 hm6.1 hlt56)
  have hd6 : 315 * p4 * p5 * p6 ∣ n := hc6'.mul_dvd_of_dvd_of_dvd hd5 hm6.2.1
  have hc7' : Nat.Coprime (315 * p4 * p5 * p6) p7 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left hc7 (hcp p4 p7 hm4.1 hm7.1 hlt47)) (hcp p5 p7 hm5.1 hm7.1 hlt57))
      (hcp p6 p7 hm6.1 hm7.1 hlt67)
  have hd7 : 315 * p4 * p5 * p6 * p7 ∣ n := hc7'.mul_dvd_of_dvd_of_dvd hd6 hm7.2.1
  have hc8' : Nat.Coprime (315 * p4 * p5 * p6 * p7) p8 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left hc8 (hcp p4 p8 hm4.1 hm8.1 hlt48)) (hcp p5 p8 hm5.1 hm8.1 hlt58))
        (hcp p6 p8 hm6.1 hm8.1 hlt68))
      (hcp p7 p8 hm7.1 hm8.1 hlt78)
  have hd8 : 315 * p4 * p5 * p6 * p7 * p8 ∣ n := hc8'.mul_dvd_of_dvd_of_dvd hd7 hm8.2.1
  have hc9' : Nat.Coprime (315 * p4 * p5 * p6 * p7 * p8) p9 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left hc9 (hcp p4 p9 hm4.1 hm9.1 hlt49)) (hcp p5 p9 hm5.1 hm9.1 hlt59))
          (hcp p6 p9 hm6.1 hm9.1 hlt69))
        (hcp p7 p9 hm7.1 hm9.1 hlt79))
      (hcp p8 p9 hm8.1 hm9.1 hlt89)
  have hd9 : 315 * p4 * p5 * p6 * p7 * p8 * p9 ∣ n := hc9'.mul_dvd_of_dvd_of_dvd hd8 hm9.2.1
  have hc10' : Nat.Coprime (315 * p4 * p5 * p6 * p7 * p8 * p9) p10 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left hc10 (hcp p4 p10 hm4.1 hm10.1 hlt40)) (hcp p5 p10 hm5.1 hm10.1 hlt50))
            (hcp p6 p10 hm6.1 hm10.1 hlt60))
          (hcp p7 p10 hm7.1 hm10.1 hlt70))
        (hcp p8 p10 hm8.1 hm10.1 hlt80))
      (hcp p9 p10 hm9.1 hm10.1 hlt90)
  have hd10 : 315 * p4 * p5 * p6 * p7 * p8 * p9 * p10 ∣ n := hc10'.mul_dvd_of_dvd_of_dvd hd9 hm10.2.1
  set d := 315 * p4 * p5 * p6 * p7 * p8 * p9
  set Q := p4 * p5 * p6 * p7 * p8 * p9
  have hd_eq : d = 315 * Q := by dsimp [d, Q]; ring
  have hQ_pos : 0 < Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm4.1.pos hm5.1.pos) hm6.1.pos) hm7.1.pos) hm8.1.pos) hm9.1.pos
  have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.mul_pos (by decide) hQ_pos
  have hd10_le : d * p10 ≤ n := Nat.le_of_dvd ha.pos hd10
  have hd_lt : d < n := lt_of_lt_of_le (by have := hm10.1.two_le; nlinarith only [hd_pos, this]) hd10_le
  have hd_def := deficient_sigma hd_pos.ne' (hprim d (Nat.mem_properDivisors.mpr ⟨hd9, hd_lt⟩))
  have hsig_d : sigma 1 d = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1) * (p9 + 1) := by
    dsimp [d]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc9',
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc8',
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc7',
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc6',
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc5',
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc4,
      sigma_315, sigma_one_prime hm4.1, sigma_one_prime hm5.1, sigma_one_prime hm6.1,
      sigma_one_prime hm7.1, sigma_one_prime hm8.1, sigma_one_prime hm9.1]
  rw [hsig_d, hd_eq] at hd_def
  set S6 := p5 * p6 * p7 * p8 * p9 + p4 * p6 * p7 * p8 * p9 + p4 * p5 * p7 * p8 * p9 +
            p4 * p5 * p6 * p8 * p9 + p4 * p5 * p6 * p7 * p9 + p4 * p5 * p6 * p7 * p8
  have h104_lt : 104 * S6 < Q := by
    have hexp := prod_add_one_ge p4 p5 p6 p7 p8 p9
    have hmul : 624 * (Q + S6) < 630 * Q := by
      calc 624 * (Q + S6) ≤ 624 * ((p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1) * (p9 + 1)) :=
            Nat.mul_le_mul_left 624 hexp
        _ = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1) * (p9 + 1) := by ring
        _ < 2 * (315 * Q) := hd_def
        _ = 630 * Q := by ring
    linarith only [hmul]
  have hamgm := amgm6 (p5 * p6 * p7 * p8 * p9) (p4 * p6 * p7 * p8 * p9) (p4 * p5 * p7 * p8 * p9)
    (p4 * p5 * p6 * p8 * p9) (p4 * p5 * p6 * p7 * p9) (p4 * p5 * p6 * p7 * p8)
  have hprod_Q5 : (p5 * p6 * p7 * p8 * p9) * (p4 * p6 * p7 * p8 * p9) * (p4 * p5 * p7 * p8 * p9) *
      (p4 * p5 * p6 * p8 * p9) * (p4 * p5 * p6 * p7 * p9) * (p4 * p5 * p6 * p7 * p8) = Q ^ 5 := by
    dsimp [Q]; ring
  rw [hprod_Q5] at hamgm
  have h624_Q : 624 ^ 6 * Q ^ 5 < Q ^ 6 := by
    have hpow : (104 * S6) ^ 6 < Q ^ 6 := Nat.pow_lt_pow_left h104_lt (by decide)
    have hmul : 104 ^ 6 * (46656 * Q ^ 5) ≤ 104 ^ 6 * S6 ^ 6 := Nat.mul_le_mul_left _ hamgm
    calc 624 ^ 6 * Q ^ 5 = 104 ^ 6 * (46656 * Q ^ 5) := by ring
      _ ≤ 104 ^ 6 * S6 ^ 6 := hmul
      _ = (104 * S6) ^ 6 := (mul_pow 104 S6 6).symm
      _ < Q ^ 6 := hpow
  have hQ_gt : 624 ^ 6 < Q := by
    have h1 : 624 ^ 6 * Q ^ 5 < Q * Q ^ 5 := by simpa only [pow_succ'] using h624_Q
    exact Nat.lt_of_mul_lt_mul_right h1
  have hQ_lt_p10 : Q < p10 ^ 6 := by
    dsimp [Q]
    calc p4 * p5 * p6 * p7 * p8 * p9
        < p10 * p10 * p10 * p10 * p10 * p10 :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt hlt40 hlt50) hlt60) hlt70) hlt80) hlt90
      _ = p10 ^ 6 := by ring
  have hp10_gt : 624 < p10 := by
    by_contra! hle
    have hpow : p10 ^ 6 ≤ 624 ^ 6 := Nat.pow_le_pow_left hle 6
    exact absurd (lt_trans hQ_gt hQ_lt_p10) (not_lt_of_ge hpow)
  have hn_gt : 315 * 624 ^ 7 < n := by
    have h1 : 624 ^ 6 * 624 < Q * p10 := Nat.mul_lt_mul_of_lt_of_lt hQ_gt hp10_gt
    have h2 : 315 * (624 ^ 6 * 624) < 315 * (Q * p10) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
    have h3 : 315 * (Q * p10) = d * p10 := by rw [hd_eq]; ring
    have h4 : 315 * 624 ^ 7 = 315 * (624 ^ 6 * 624) := by ring
    rw [h4]; exact lt_of_lt_of_le (h3 ▸ h2) hd10_le
  have hbig : 10 ^ 21 ≤ 315 * 624 ^ 7 := by decide +kernel
  exact absurd (lt_trans hn_gt hbound) (not_lt_of_ge hbig)

end Erdos470Card10Div315

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1.H1 := by
  intro n hbound _ ha hprim h3 hcard h9 _ h5 h7
  exact Erdos470Card10Div315.main_solution n hbound ha hprim h3 hcard h9 h5 h7
