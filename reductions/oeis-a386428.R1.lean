import OMAStatements.S_oeis_a386428

-- Reduction oeis-a386428.R1 of the Descartes-Frenicle-Sorli conjecture (k > 0).
-- Eliminates 105 ∣ n (Sylvester), proves 3 ∤ r → p % 12 = 1, and rules out (p = 5 ∧ k = 1),
-- splitting the remaining problem into H1 (3 ∣ r) and H2 (3 ∤ r, p ≡ 1 mod 12).

namespace OMA.R_oeis_a386428_R1

open Finset OMA.S_oeis_a386428

def H1 : Prop :=
  ∀ n p k r m : ℕ,
    Odd n → n = p ^ (1 + 4 * k) * r ^ 2 → p.Prime → p = 1 + 4 * m →
    0 < k → 1 < r → Nat.Coprime p r → Nat.Perfect n →
    ¬ 105 ∣ n → 3 ∣ r → ¬ (p = 5 ∧ k = 1) → False

def H2 : Prop :=
  ∀ n p k r m : ℕ,
    Odd n → n = p ^ (1 + 4 * k) * r ^ 2 → p.Prime → p = 1 + 4 * m →
    0 < k → 1 < r → Nat.Coprime p r → Nat.Perfect n →
    ¬ 3 ∣ r → p % 12 = 1 → False

private lemma abundancy_mono (m n : ℕ) (hmn : m ∣ n) (hn : 0 < n) :
    n * ∑ d ∈ m.divisors, d ≤ m * ∑ d ∈ n.divisors, d := by
  calc n * ∑ d ∈ m.divisors, d = n * ∑ d ∈ m.divisors, m / d := by
        rw [Nat.sum_div_divisors m (fun x => x)]
    _ = ∑ d ∈ m.divisors, n * (m / d) := Finset.mul_sum _ _ _
    _ = ∑ d ∈ m.divisors, m * (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdn : d ∣ n := hdm.trans hmn
        rw [← Nat.mul_div_assoc _ hdm, ← Nat.mul_div_assoc _ hdn, Nat.mul_comm]
    _ ≤ ∑ d ∈ n.divisors, m * (n / d) :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hmn)
    _ = m * ∑ d ∈ n.divisors, n / d := (Finset.mul_sum _ _ _).symm
    _ = m * ∑ d ∈ n.divisors, d := by rw [Nat.sum_div_divisors n (fun x => x)]

private lemma sq_dvd_of_odd_perfect (n p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn : Nat.Perfect n) (hodd : Odd n) (hpn : p ∣ n) : p ^ 2 ∣ n := by
  by_contra h
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).1 hn
  obtain ⟨m, rfl⟩ := hpn
  have hpm : ¬ p ∣ m := fun hd => h (by obtain ⟨k, rfl⟩ := hd; exact ⟨k, by ring⟩)
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  have hS := Nat.Coprime.sum_divisors_mul hcop
  have hSp : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
    ring
  have h4 : 4 ∣ p + 1 := by omega
  have h4' : 4 ∣ 2 * (p * m) := by
    rw [← h2n, hS, hSp]
    exact Dvd.dvd.mul_right h4 _
  have h2 : 2 ∣ p * m := by omega
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

private lemma not_dvd_105 (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n) : ¬ 105 ∣ n := by
  intro h105
  have h3 : 3 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h5 : 5 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h7 : 7 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h9 : 3 ^ 2 ∣ n := sq_dvd_of_odd_perfect n 3 (by norm_num) (by norm_num) hn hodd h3
  have h49 : 7 ^ 2 ∣ n := sq_dvd_of_odd_perfect n 7 (by norm_num) (by norm_num) hn hodd h7
  have h441 : 3 ^ 2 * 7 ^ 2 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9 h49
  have h2205 : 3 ^ 2 * 7 ^ 2 * 5 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h441 h5
  have key := abundancy_mono (3 ^ 2 * 7 ^ 2 * 5) n h2205 hn.2
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).1 hn
  have hS : ∑ d ∈ (3 ^ 2 * 7 ^ 2 * 5 : ℕ).divisors, d = 4446 := by
    rw [Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2 * 7 ^ 2) 5),
      Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2) (7 ^ 2))]
    decide
  rw [h2n, hS] at key
  have hpos := hn.2
  omega

private lemma sum_divisors_prime_pow_mod3 (p e : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2)
    (he : Odd e) : 3 ∣ ∑ d ∈ (p ^ e).divisors, d := by
  rw [Nat.sum_divisors_prime_pow hp]
  have hmod : ∀ i : ℕ, (∑ j ∈ Finset.range (2 * i + 2), p ^ j) % 3 = 0 := by
    intro i
    induction i with
    | zero =>
      simp only [Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, pow_zero, pow_one]
      omega
    | succ i ih =>
      have hsplit : 2 * (i + 1) + 2 = (2 * i + 2) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2i2 : p ^ (2 * i + 2) % 3 = 1 := by
        rw [Nat.pow_mod, hp3]
        have h2 : 2 * i + 2 = 2 * (i + 1) := by ring
        rw [h2, pow_mul, Nat.pow_mod]
        norm_num
      have h2i3 : p ^ (2 * i + 3) % 3 = 2 := by
        have : p ^ (2 * i + 3) = p ^ (2 * i + 2) * p := by ring
        rw [this, Nat.mul_mod, h2i2, hp3]
      omega
  obtain ⟨i, rfl⟩ := he
  have hlen : 2 * i + 1 + 1 = 2 * i + 2 := by ring
  exact Nat.dvd_of_mod_eq_zero (by simpa [hlen] using hmod i)

private lemma dvd_r_of_p_mod3_eq2 {n p k r : ℕ}
    (hn : n = p ^ (1 + 4 * k) * r ^ 2) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hcop : Nat.Coprime p r) (hperf : Nat.Perfect n) : 3 ∣ r := by
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf
  have hcop_pow : Nat.Coprime (p ^ (1 + 4 * k)) (r ^ 2) :=
    Nat.Coprime.pow (1 + 4 * k) 2 hcop
  have hmul : ∑ d ∈ n.divisors, d =
      (∑ d ∈ (p ^ (1 + 4 * k)).divisors, d) * (∑ d ∈ (r ^ 2).divisors, d) := by
    rw [hn]
    exact Nat.Coprime.sum_divisors_mul hcop_pow
  have h3_sum : 3 ∣ ∑ d ∈ (p ^ (1 + 4 * k)).divisors, d :=
    sum_divisors_prime_pow_mod3 p (1 + 4 * k) hp hp3 ⟨2 * k, by ring⟩
  have h3_2n : 3 ∣ 2 * n := by
    rw [← h2n, hmul]
    exact Dvd.dvd.mul_right h3_sum _
  have h3_n : 3 ∣ n := (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3_2n |>.resolve_left (by norm_num)
  rw [hn] at h3_n
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3_n with h3p | h3r2
  · have h3p' : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3p
    omega
  · exact Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3r2

private lemma not_p5_k1 {n p k r : ℕ}
    (hn : n = p ^ (1 + 4 * k) * r ^ 2)
    (hcop : Nat.Coprime p r) (hperf : Nat.Perfect n)
    (h105 : ¬ 105 ∣ n) (hp5 : p = 5) (hk1 : k = 1) : False := by
  subst hp5 hk1
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf
  have hcop_pow : Nat.Coprime (5 ^ 5) (r ^ 2) := Nat.Coprime.pow 5 2 hcop
  have hmul : ∑ d ∈ n.divisors, d =
      (∑ d ∈ (5 ^ 5).divisors, d) * (∑ d ∈ (r ^ 2).divisors, d) := by
    rw [hn]
    exact Nat.Coprime.sum_divisors_mul hcop_pow
  have hval : ∑ d ∈ (5 ^ 5 : ℕ).divisors, d = 3906 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h3906 : 3906 ∣ 2 * n := by
    rw [← h2n, hmul, hval]
    exact dvd_mul_right 3906 _
  have h21 : 21 ∣ n := by omega
  have h5n : 5 ∣ n := by
    rw [hn]
    exact Dvd.dvd.mul_right (dvd_pow_self 5 (by norm_num)) _
  have h105n : 105 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h21 h5n
  exact h105 h105n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386428.main := by
  intro h1 h2 n hterm hperf
  rcases hterm with ⟨p, k, r, m, hodd, hn, hp, hpm, hk, hr, hcop⟩
  have h105 : ¬ 105 ∣ n := not_dvd_105 n hperf hodd
  by_cases h3r : 3 ∣ r
  · exact h1 n p k r m hodd hn hp hpm hk hr hcop hperf h105 h3r
      (fun ⟨hp5, hk1⟩ => not_p5_k1 hn hcop hperf h105 hp5 hk1)
  · have hp3 : p % 3 = 1 := by
      have hp_ne3 : p ≠ 3 := by omega
      have hmod_ne0 : p % 3 ≠ 0 := fun h0 =>
        hp_ne3 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) |>.resolve_left (by norm_num)).symm
      by_contra hne1
      have hp3_2 : p % 3 = 2 := by omega
      exact h3r (dvd_r_of_p_mod3_eq2 hn hp hp3_2 hcop hperf)
    have hp12 : p % 12 = 1 := by omega
    exact h2 n p k r m hodd hn hp hpm hk hr hcop hperf h3r hp12

end OMA.R_oeis_a386428_R1
