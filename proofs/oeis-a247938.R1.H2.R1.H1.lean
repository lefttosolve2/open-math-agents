import OMAReductions.R_oeis_a247938_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer

-- Step oeis-a247938.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a247938.R1.H2.R1
-- Credit: @op200
-- H1 := ∀ n : ℕ, 1 ≤ n → prime n < 32 → ratio n ≤ 135/128

/-!
# Step oeis-a247938.R1.H2.R1.H1: prime exponents below 32

The prime exponents below 32 are 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31. For all of them
except 23 the Mersenne number `2^p - 1` is prime (31 is handled by the Lucas-Lehmer test),
so `sigma 1 (2^p - 1) = 2^p` and the ratio equals 1.

For `p = 23` we avoid evaluating `sigma 1 (2^23 - 1)` exactly. Since
`2^23 - 1 = 47 * 178481`, the number has at most two prime factors, each at least 47.
The standard bound `sigma 1 m / m <= (1 + 1/(2p))^(number of prime factors)` then gives
`sigma 1 m / 2^23 <= (m / 2^23) * (1 + 1/46)^2 <= 20/19 < 135/128`.
-/

open OMA.S_oeis_a247938

lemma sigma_2 : ArithmeticFunction.sigma 1 (2 ^ 2 - 1) = 4 := by
  have hq : Nat.Prime (2 ^ 2 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 2 - 1) (i := 1) hq
  simpa using h

lemma sigma_3 : ArithmeticFunction.sigma 1 (2 ^ 3 - 1) = 8 := by
  have hq : Nat.Prime (2 ^ 3 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 3 - 1) (i := 1) hq
  simpa using h

lemma sigma_5 : ArithmeticFunction.sigma 1 (2 ^ 5 - 1) = 32 := by
  have hq : Nat.Prime (2 ^ 5 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 5 - 1) (i := 1) hq
  simpa using h

lemma sigma_7 : ArithmeticFunction.sigma 1 (2 ^ 7 - 1) = 128 := by
  have hq : Nat.Prime (2 ^ 7 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 7 - 1) (i := 1) hq
  simpa using h

lemma sigma_11 : ArithmeticFunction.sigma 1 (2 ^ 11 - 1) = 2160 := by
  have hfac : 2 ^ 11 - 1 = 23 * 89 := by norm_num
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 23 89)]
  have h23 : ArithmeticFunction.sigma 1 23 = 24 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 23) (i := 1) (by norm_num)
    simpa using h
  have h89 : ArithmeticFunction.sigma 1 89 = 90 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 89) (i := 1) (by norm_num)
    simpa using h
  rw [h23, h89]
  norm_num

lemma sigma_13 : ArithmeticFunction.sigma 1 (2 ^ 13 - 1) = 8192 := by
  have hq : Nat.Prime (2 ^ 13 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 13 - 1) (i := 1) hq
  simpa using h

lemma sigma_17 : ArithmeticFunction.sigma 1 (2 ^ 17 - 1) = 131072 := by
  have hq : Nat.Prime (2 ^ 17 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 17 - 1) (i := 1) hq
  simpa using h

lemma sigma_19 : ArithmeticFunction.sigma 1 (2 ^ 19 - 1) = 524288 := by
  have hq : Nat.Prime (2 ^ 19 - 1) := by norm_num
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 19 - 1) (i := 1) hq
  simpa using h

private lemma oma_geometric (q : ℚ) (hq : 1 < q) (e : ℕ) :
    (∑ j ∈ Finset.range (e+1), q^j) ≤ q^e * (1 + 1/(q-1)) := by
  have hpos : 0 < q - 1 := by linarith
  have heq : (∑ j ∈ Finset.range (e+1), q^j) * (q-1) = q^(e+1)-1 :=
    geom_sum_mul q (e+1)
  calc
    _ ≤ q^(e+1)/(q-1) := by
      apply (le_div_iff₀ hpos).2
      linarith
    _ = q^e * (1 + 1/(q-1)) := by
      rw [pow_succ]
      field_simp
      ring

private lemma oma_pow_bound (x : ℚ) (hx : 0 ≤ x) (c : ℕ) :
    (1+x)^c * (1-(c:ℚ)*x) ≤ 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have hc : (1+x)*(1-((c:ℚ)+1)*x) ≤ 1-(c:ℚ)*x := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ (c:ℚ)+1) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans ih

private lemma oma_sigma23_ratio :
    (ArithmeticFunction.sigma 1 (2^23 - 1) : ℚ) / 2^23 ≤ 135/128 := by
  let m : ℕ := 2^23 - 1
  have hm : m ≠ 0 := by dsimp [m]; norm_num
  have hfac : m = 47 * 178481 := by
    change 2^23 - 1 = 47 * 178481
    norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have hp178 : Nat.Prime 178481 := by norm_num
  have hpf : m.primeFactors = {47, 178481} := by
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpq, hdvd, -⟩
      rw [hfac] at hdvd
      rcases hpq.dvd_mul.mp hdvd with h | h
      · left
        rcases (Nat.dvd_prime hp47).mp h with h1 | h1
        · exact absurd h1 hpq.ne_one
        · exact h1
      · right
        rcases (Nat.dvd_prime hp178).mp h with h1 | h1
        · exact absurd h1 hpq.ne_one
        · exact h1
    · rintro (rfl | rfl)
      · exact ⟨hp47, by rw [hfac]; exact dvd_mul_right 47 178481, hm⟩
      · exact ⟨hp178, by rw [hfac]; exact dvd_mul_left 178481 47, hm⟩
  have hf : ∀ q ∈ m.primeFactors, (2*23+1 : ℕ) ≤ q := by
    intro q hq
    rw [hpf] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have hcard : m.primeFactors.card ≤ 2 := by rw [hpf]; simp
  let x : ℚ := 1/(2*(23:ℚ))
  have hx : 0 ≤ x := by positivity
  have hcx : (m.primeFactors.card:ℚ)*x ≤ 1/20 := by
    have hc2 : (m.primeFactors.card:ℚ) ≤ 2 := by exact_mod_cast hcard
    dsimp [x]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (23:ℚ))).2
    calc (m.primeFactors.card:ℚ) ≤ 2 := hc2
      _ ≤ 1/20 * (2 * (23:ℚ)) := by norm_num
  have hbound : (1+x)^m.primeFactors.card ≤ 20/19 := by
    have h := oma_pow_bound x hx m.primeFactors.card
    have hmul := mul_le_mul_of_nonneg_left
      (show (19/20:ℚ) ≤ 1-(m.primeFactors.card:ℚ)*x by linarith)
      (show 0 ≤ (1+x)^m.primeFactors.card by positivity)
    have h19 : (1+x)^m.primeFactors.card * (19/20) ≤ 1 := hmul.trans h
    have h20 : (0:ℚ) ≤ 20/19 := by norm_num
    calc (1+x)^m.primeFactors.card
        = (1+x)^m.primeFactors.card * (19/20) * (20/19) := by ring
      _ ≤ 1 * (20/19) := mul_le_mul_of_nonneg_right h19 h20
      _ = 20/19 := by norm_num
  have hsig : (ArithmeticFunction.sigma 1 m : ℚ) ≤ (m:ℚ)*(1+x)^m.primeFactors.card := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    push_cast
    simp only [mul_one]
    calc
      _ ≤ ∏ q ∈ m.primeFactors, (q:ℚ)^(m.factorization q)*(1+x) := by
        apply Finset.prod_le_prod
        · intro q _
          positivity
        intro q hq
        have hq2 : 2*(23:ℚ)+1 ≤ (q:ℚ) := by exact_mod_cast hf q hq
        have hhq : 1 < (q:ℚ) := by linarith
        refine (oma_geometric (q:ℚ) hhq _).trans ?_
        gcongr
        dsimp [x]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by
        have hprod : (∏ q ∈ m.primeFactors, (q:ℚ)^(m.factorization q)) = (m:ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
        rw [Finset.prod_mul_distrib, Finset.prod_const, hprod]
  have hle : (m:ℚ) ≤ (2:ℚ)^23 := by
    exact_mod_cast (Nat.sub_le (2^23) 1)
  have hs := hsig.trans (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (m:ℚ)))
  apply (div_le_iff₀ (by positivity : 0 < (2:ℚ)^23)).2
  change (ArithmeticFunction.sigma 1 m : ℚ) ≤ _
  have h := mul_le_mul_of_nonneg_right hle (by norm_num : 0 ≤ (20/19:ℚ))
  rw [mul_comm (135/128 : ℚ)]
  exact (hs.trans h).trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

lemma sigma_29 : ArithmeticFunction.sigma 1 (2 ^ 29 - 1) = 539922240 := by
  have hfac : 2 ^ 29 - 1 = 233 * (1103 * 2089) := by norm_num
  rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 233 (1103 * 2089)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 1103 2089)]
  have h233 : ArithmeticFunction.sigma 1 233 = 234 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 233) (i := 1) (by norm_num)
    simpa using h
  have h1103 : ArithmeticFunction.sigma 1 1103 = 1104 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 1103) (i := 1) (by norm_num)
    simpa using h
  have h2089 : ArithmeticFunction.sigma 1 2089 = 2090 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2089) (i := 1) (by norm_num)
    simpa using h
  rw [h233, h1103, h2089]
  norm_num

lemma sigma_31 : ArithmeticFunction.sigma 1 (2 ^ 31 - 1) = 2147483648 := by
  have hq : Nat.Prime (2 ^ 31 - 1) := by
    have h := lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)
    simpa [mersenne] using h
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2 ^ 31 - 1) (i := 1) hq
  simpa using h

theorem OMA.solution : OMA.R_oeis_a247938_R1_H2_R1.H1 := by
  intro n hn hlt
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  rw [ratio]
  generalize hpdef : prime n = p at hp ⊢
  have hp2 : 2 ≤ p := hp.two_le
  have hp32 : p < 32 := by omega
  interval_cases p <;> first
    | (norm_num at hp; done)
    | (rw [sigma_2]; norm_num)
    | (rw [sigma_3]; norm_num)
    | (rw [sigma_5]; norm_num)
    | (rw [sigma_7]; norm_num)
    | (rw [sigma_11]; norm_num)
    | (rw [sigma_13]; norm_num)
    | (rw [sigma_17]; norm_num)
    | (rw [sigma_19]; norm_num)
    | (rw [sigma_29]; norm_num)
    | (rw [sigma_31]; norm_num)
    | (exact oma_sigma23_ratio)
