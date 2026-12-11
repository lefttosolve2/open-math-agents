import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2`:
Every odd primitive abundant `n < 10^21` with `9` distinct prime factors, `3^12 ‖ n`, `5 ∣ n`, and `¬ 7 ∣ n`
is pseudoperfect.

Pure algebraic + AM-GM proof (zero search):
1. **Bounding `v_5(n) ≤ 2`**:
   If `3 ≤ v_5(n)`, then `125 ∣ n` and `σ(5^a)/5^a ≥ 31/25`. Deficiency of `m = n / 3` gives
   `∑_{p ∈ S} 1/p < 1/13`, so 7-prime AM-GM yields `10^21 < 3^12 * 125 * 91^7 < n < 10^21`.
2. **Proving `3 ∣ σ(n)`**:
   If `¬ 3 ∣ σ(n)`, then `v_5(n) = 2` (since `v_5(n) = 1` gives `6 ∣ σ(n)`). If any `p ∈ S` has `e_p ≥ 2`,
   then `n ≥ 3^12 * 25 * 11 * ∏_{q ∈ S} q > 3^12 * 25 * 11 * 91^7 > 10^21`. Thus all `e_p = 1`, so
   `¬ 3 ∣ (p + 1)` forces `p ≡ 1 (mod 6)` and `p ≥ 13` for all `p ∈ S`.
   - `min(S) ∈ {13, 19, 31, 37, 43, 61}`: ruled out by 6-prime AM-GM on `S \ {min(S)}`.
   - `min(S) = 67` and second min `= 73`: ruled out by 5-prime AM-GM (`M = 110`) on the remaining 5 primes.
   - Otherwise `min(S) ≥ 67` and the other 6 primes are `≡ 1 (mod 6)` and `≥ 79`, giving product
     `≥ 3^12 * 25 * 67 * 79 * 97 * 103 * 109 * 127 * 139 > 10^21`.
3. **Ordered `Covers3` prime-power divisor-chain lifting**:
   Since `3 ∣ σ(n)` and `v_5(n) ≤ 2`, ternary induction gives `Covers3 (3^12 * 5^a).divisors 2125761`.
   Peeling `pmax = max(S)`, every `p ∈ S \ {pmax}` satisfies `p ≤ 23306` (`3p - 3 ≤ 2125761`). Lifting `S \ {pmax}`
   first multiplies the coverage bound by `≥ 14549535`, easily accommodating `pmax ≤ 25865794`.
4. **Closing**:
   Deficiency of `m = n / 3` bounds `E = σ(n) - 2n < 2 * 5^a * P ≤ 50 * P ≤ 2125761 * P` and `E < n`,
   with `3 ∣ E`. Taking the complement in `n.properDivisors` yields `n.Pseudoperfect`.
-/

open scoped BigOperators
open ArithmeticFunction

private lemma sigma_3_pow_11 : sigma 1 (3 ^ 11) = 265720 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_3_pow_12 : sigma 1 (3 ^ 12) = 797161 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_five : sigma 1 5 = 6 := by decide

private lemma sigma_lt_two_mul_of_deficient {m : ℕ} (hm : m.Deficient) :
    sigma 1 m < 2 * m := by
  have hdef : ∑ i ∈ m.properDivisors, i < m := hm
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by simp [sigma_apply]
  omega

private lemma two_mul_lt_sigma_of_abundant {n : ℕ} (hn : n.Abundant) :
    2 * n < sigma 1 n := by
  have hab : n < ∑ i ∈ n.properDivisors, i := hn
  have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by simp [sigma_apply]
  omega

private lemma sigma_prime_pow_ge_add_pred {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  have hsig : sigma 1 (p ^ e) = ∑ d ∈ (p ^ e).divisors, d := by simp [sigma_apply]
  rw [hsig]
  have hne : p ^ e ≠ p ^ (e - 1) := by
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hmem1 : p ^ e ∈ (p ^ e).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero e hp.ne_zero⟩
  have hmem2 : p ^ (e - 1) ∈ (p ^ e).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hsub : ({p ^ e, p ^ (e - 1)} : Finset ℕ) ⊆ (p ^ e).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hle : ∑ d ∈ ({p ^ e, p ^ (e - 1)} : Finset ℕ), d ≤ ∑ d ∈ (p ^ e).divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hle
  exact hle

private lemma sigma_five_pow_ge_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    (31 : ℝ) / 25 ≤ (sigma 1 (5 ^ a) : ℝ) / (5 ^ a : ℝ) := by
  have h5a0 : (0 : ℝ) < (5 ^ a : ℝ) := by positivity
  rw [le_div_iff₀ h5a0]
  have hsig : sigma 1 (5 ^ a) = ∑ d ∈ (5 ^ a).divisors, d := by simp [sigma_apply]
  have hlt1 : 5 ^ (a - 2) < 5 ^ (a - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 5 ^ (a - 1) < 5 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsub : ({5 ^ a, 5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ) ⊆ (5 ^ a).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 5 (by omega), by positivity⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 5 (by omega), by positivity⟩
  have hsum3 : 5 ^ a + 5 ^ (a - 1) + 5 ^ (a - 2) ≤ sigma 1 (5 ^ a) := by
    rw [hsig]
    have h1 : 5 ^ a ∉ ({5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : 5 ^ (a - 1) ≠ 5 ^ (a - 2) := by omega
    have hle : ∑ d ∈ ({5 ^ a, 5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ), d ≤
        ∑ d ∈ (5 ^ a).divisors, d := Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert h1, Finset.sum_pair h2] at hle
    omega
  have hcast : ((5 ^ a : ℕ) : ℝ) + ((5 ^ (a - 1) : ℕ) : ℝ) + ((5 ^ (a - 2) : ℕ) : ℝ) ≤
      (sigma 1 (5 ^ a) : ℝ) := by exact_mod_cast hsum3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hmul : (31 : ℝ) / 25 * (5 ^ (k + 2) : ℝ) =
      (5 ^ (k + 2) : ℝ) + (5 ^ (k + 1) : ℝ) + (5 ^ k : ℝ) := by
    simp only [pow_succ]
    ring
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [h1, h2] at hcast
  rw [hmul]
  simpa using hcast

private lemma sigma_prime_pow_div_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (1 : ℝ) + 1 / (p : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) / (p ^ e : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpe0 : (0 : ℝ) < (p ^ e : ℝ) := by positivity
  rw [le_div_iff₀ hpe0]
  have hnat : (p ^ e + p ^ (e - 1) : ℕ) ≤ sigma 1 (p ^ e) := sigma_prime_pow_ge_add_pred hp he
  have hcast : ((p ^ e : ℕ) : ℝ) + ((p ^ (e - 1) : ℕ) : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) := by
    exact_mod_cast hnat
  have hmul : (1 + 1 / (p : ℝ)) * (p ^ e : ℝ) = (p ^ e : ℝ) + (p ^ (e - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [hmul]
  simpa using hcast

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sigma_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    sigma 1 (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, sigma 1 (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes haP (hsP p hp)).mpr hne).pow (f a) (f p)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsP]

private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  exact sigma_prod_prime_pow m.primeFactors m.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)

/- Generic AM-GM product lower bound from reciprocal sum upper bound -/

private lemma amgm_prod_gt {T : Finset ℕ} {k : ℕ} {M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hcard : T.card = k) (hT_pos : ∀ p ∈ T, 0 < p)
    (hsum : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) < (k : ℝ) / M) :
    M ^ k < ∏ p ∈ T, (p : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hamgm :
      ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        ∑ p ∈ T, ((1 : ℝ) / (k : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
    refine Real.geom_mean_le_arith_mean_weighted T (fun _ => (1 : ℝ) / (k : ℝ))
      (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) ?_ (fun _ _ => by positivity)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  have harith_lt : ∑ p ∈ T, ((1 : ℝ) / (k : ℝ)) * ((1 : ℝ) / (p : ℝ)) < 1 / M := by
    rw [← Finset.mul_sum]
    have h1 : (1 : ℝ) / (k : ℝ) * ∑ p ∈ T, (1 : ℝ) / (p : ℝ) < (1 : ℝ) / (k : ℝ) * ((k : ℝ) / M) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    have h2 : (1 : ℝ) / (k : ℝ) * ((k : ℝ) / M) = 1 / M := by field_simp
    linarith
  have hgeom_lt : ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) < 1 / M :=
    lt_of_le_of_lt hamgm harith_lt
  have hpow_lt :
      (∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ k < (1 / M) ^ k :=
    pow_lt_pow_left₀ hgeom_lt (Finset.prod_nonneg (fun _ _ => by positivity)) (Nat.ne_of_gt hk)
  have hgeom_pow :
      (∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ k = ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hgeom_pow, Finset.prod_div_distrib, Finset.prod_const_one, one_div_pow] at hpow_lt
  have hprod_pos : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hT_pos p hp))
  exact (one_div_lt_one_div hprod_pos (by positivity)).mp hpow_lt

/- Lower bound on `∏_{p ∈ S} (1 + 1/p)` from `σ(m) < 2m` when `2 ≤ v_5(n)` -/

private lemma prod_one_add_inv_lt_of_v5_ge2 {n m : ℕ} {S : Finset ℕ}
    (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m) (ha2 : 2 ≤ n.factorization 5)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (hm_fac_prod : m = 3 ^ 11 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 11) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) < 2 := by
  have hsig_div_eq :
      (sigma 1 m : ℝ) / (m : ℝ) =
        ((sigma 1 (3 ^ 11) : ℝ) / (3 ^ 11 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) *
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    rw [hsig_m, hm_fac_prod]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have h3_val : (sigma 1 (3 ^ 11) : ℝ) / (3 ^ 11 : ℝ) = (265720 : ℝ) / 177147 := by
    rw [sigma_3_pow_11]; norm_num
  have h5_lb : (31 : ℝ) / 25 ≤ (sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ) :=
    sigma_five_pow_ge_of_two_le ha2
  have hS_prod_lb :
      ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) ≤
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    exact sigma_prime_pow_div_ge (hS_prime p hp) (hS_epos p hp)
  have hm_lt_two : (sigma 1 m : ℝ) / (m : ℝ) < 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [div_lt_iff₀ hm_pos]
    exact_mod_cast hm_def
  have h2 :
      ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) ≤
        ((sigma 1 (3 ^ 11) : ℝ) / (3 ^ 11 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) := by
    rw [h3_val]
    exact mul_le_mul_of_nonneg_left h5_lb (by positivity)
  have h3 :
      ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) ≤
        (sigma 1 m : ℝ) / (m : ℝ) := by
    rw [hsig_div_eq]
    exact mul_le_mul h2 hS_prod_lb (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  linarith

private lemma prod_gt_91_pow_7 {n m : ℕ} {S : Finset ℕ}
    (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m) (ha2 : 2 ≤ n.factorization 5)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime) (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (hm_fac_prod : m = 3 ^ 11 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 11) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    (91 : ℝ) ^ (7 : ℕ) < ∏ p ∈ S, (p : ℝ) := by
  have hprod := prod_one_add_inv_lt_of_v5_ge2 hm0 hm_def ha2 hS_prime hS_epos hm_fac_prod hsig_m
  have hsum_le := one_add_sum_le_prod_one_add S (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
  have hsum_lt : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < (7 : ℝ) / 91 := by
    have : ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) < 2 := by
      have hpos : (0 : ℝ) ≤ ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_le hpos]
    linarith
  exact amgm_prod_gt (by omega) (by norm_num) hS_card (fun p hp => (hS_prime p hp).pos) hsum_lt

private lemma v5_le_two_of_v3_12 {n m : ℕ} {S : Finset ℕ}
    (hn : n < 10 ^ 21) (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime) (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (hn_fac_prod : n = 3 ^ 12 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hm_fac_prod : m = 3 ^ 11 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 11) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    n.factorization 5 ≤ 2 := by
  by_contra hgt
  have ha3 : 3 ≤ n.factorization 5 := by omega
  have h91 := prod_gt_91_pow_7 hm0 hm_def (by omega) hS_card hS_prime hS_epos hm_fac_prod hsig_m
  have hprod_le_pow : ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (hS_prime p hp).pos (hS_epos p hp)
  have h125_le : 125 ≤ 5 ^ n.factorization 5 := by
    calc (125 : ℕ) = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) ha3
  have hn_lb_nat : 3 ^ 12 * (125 * ∏ p ∈ S, p) ≤ n := by
    rw [hn_fac_prod]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h125_le hprod_le_pow)
  have hn_lb_real : (3 ^ 12 * 125 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have h : ((3 ^ 12 * (125 * ∏ p ∈ S, p) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lb_nat
    push_cast at h
    linarith
  have h91_mul : (3 ^ 12 * 125 : ℝ) * (91 : ℝ) ^ (7 : ℕ) < (3 ^ 12 * 125 : ℝ) * ∏ p ∈ S, (p : ℝ) :=
    mul_lt_mul_of_pos_left h91 (by positivity)
  have hn_lt_real : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
  have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 12 * 125 : ℝ) * (91 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith

/- Helper lemmas to refute `¬ 3 ∣ σ(n)` when `v_3 = 12` -/

private lemma contra_p1_amgm {n : ℕ} {S : Finset ℕ} {p1 : ℕ} {M : ℝ}
    (hn : n < 10 ^ 21) (hp1_mem : p1 ∈ S) (hM : 0 < M)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime)
    (hprod_lt : ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) < 2)
    (hn_lb : (3 ^ 12 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ))
    (hab_ok : 2 ≤ ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (p1 : ℝ)) * (1 + 6 / M))
    (hsize_ok : (10 ^ 21 : ℝ) ≤ (3 ^ 12 * 25 : ℝ) * (p1 : ℝ) * M ^ (6 : ℕ)) :
    False := by
  set T := S.erase p1
  have hT_card : T.card = 6 := by rw [Finset.card_erase_of_mem hp1_mem, hS_card]
  have hsplit_ab : ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) =
      ((1 : ℝ) + 1 / (p1 : ℝ)) * ∏ p ∈ T, ((1 : ℝ) + 1 / (p : ℝ)) :=
    (Finset.mul_prod_erase S (fun p => (1 : ℝ) + 1 / (p : ℝ)) hp1_mem).symm
  have hsplit_p : ∏ p ∈ S, (p : ℝ) = (p1 : ℝ) * ∏ p ∈ T, (p : ℝ) :=
    (Finset.mul_prod_erase S (fun p => (p : ℝ)) hp1_mem).symm
  have hsum_le := one_add_sum_le_prod_one_add T (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
  have hsum_lt : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) < (6 : ℝ) / M := by
    rw [hsplit_ab] at hprod_lt
    have hcoeff : (0 : ℝ) < ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (p1 : ℝ)) := by
      positivity
    have h1 : ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (p1 : ℝ)) *
        (1 + ∑ p ∈ T, (1 : ℝ) / (p : ℝ)) < 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hcoeff)
      linarith
    have h2 : ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (p1 : ℝ)) *
        (1 + ∑ p ∈ T, (1 : ℝ) / (p : ℝ)) <
      ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (p1 : ℝ)) * (1 + 6 / M) :=
      lt_of_lt_of_le h1 hab_ok
    have h3 : 1 + ∑ p ∈ T, (1 : ℝ) / (p : ℝ) < 1 + 6 / M := lt_of_mul_lt_mul_left h2 (le_of_lt hcoeff)
    linarith
  have hM6 : M ^ (6 : ℕ) < ∏ p ∈ T, (p : ℝ) :=
    amgm_prod_gt (by omega) hM hT_card (fun p hp => (hS_prime p (Finset.mem_of_mem_erase hp)).pos) hsum_lt
  have hp1_pos : (0 : ℝ) < (p1 : ℝ) := Nat.cast_pos.mpr (hS_prime p1 hp1_mem).pos
  have hmul : (3 ^ 12 * 25 : ℝ) * (p1 : ℝ) * M ^ (6 : ℕ) < (3 ^ 12 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) := by
    rw [hsplit_p, ← mul_assoc]
    exact mul_lt_mul_of_pos_left hM6 (by positivity)
  have hn_lt : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
  linarith

private lemma prod_six_primes_1mod6_ge79 (T : Finset ℕ) (hcard : T.card = 6)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 6 = 1 ∧ 79 ≤ p) :
    79 * 97 * 103 * 109 * 127 * 139 ≤ ∏ p ∈ T, p := by
  have hstep : ∀ (U : Finset ℕ) (k lb : ℕ), U.card = k + 1 → (∀ x ∈ U, lb ≤ x) →
      ∃ m ∈ U, lb ≤ m ∧ (U.erase m).card = k ∧ ∀ x ∈ U.erase m, m < x := by
    intro U k lb hc hlb
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨U.min' hne, Finset.min'_mem U hne, hlb _ (Finset.min'_mem U hne), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.min'_mem U hne), hc]; omega
    · intro x hx
      have hne' := (Finset.mem_erase.mp hx).1
      have hle := Finset.min'_le U x (Finset.mem_of_mem_erase hx)
      omega
  obtain ⟨m1, hm1, h1ge, hc1, h1lt⟩ := hstep T 5 79 hcard (fun x hx => (hT x hx).2.2)
  set T1 := T.erase m1
  have hT1 : ∀ x ∈ T1, 97 ≤ x := fun x hx => by
    have hmem : x ∈ T := Finset.mem_of_mem_erase hx
    obtain ⟨hxP, hx6, _⟩ := hT x hmem
    have hgt : 79 < x := lt_of_le_of_lt h1ge (h1lt x hx)
    have h85 : x ≠ 85 := fun h => (by norm_num : ¬ Nat.Prime 85) (h ▸ hxP)
    have h91 : x ≠ 91 := fun h => (by norm_num : ¬ Nat.Prime 91) (h ▸ hxP)
    omega
  obtain ⟨m2, hm2, h2ge, hc2, h2lt⟩ := hstep T1 4 97 hc1 hT1
  set T2 := T1.erase m2
  have hT2 : ∀ x ∈ T2, 103 ≤ x := fun x hx => by
    have hmem : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    obtain ⟨_, hx6, _⟩ := hT x hmem
    have hgt : 97 < x := lt_of_le_of_lt h2ge (h2lt x hx)
    omega
  obtain ⟨m3, hm3, h3ge, hc3, h3lt⟩ := hstep T2 3 103 hc2 hT2
  set T3 := T2.erase m3
  have hT3 : ∀ x ∈ T3, 109 ≤ x := fun x hx => by
    have hmem : x ∈ T :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    obtain ⟨_, hx6, _⟩ := hT x hmem
    have hgt : 103 < x := lt_of_le_of_lt h3ge (h3lt x hx)
    omega
  obtain ⟨m4, hm4, h4ge, hc4, h4lt⟩ := hstep T3 2 109 hc3 hT3
  set T4 := T3.erase m4
  have hT4 : ∀ x ∈ T4, 127 ≤ x := fun x hx => by
    have hmem : x ∈ T := Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    obtain ⟨hxP, hx6, _⟩ := hT x hmem
    have hgt : 109 < x := lt_of_le_of_lt h4ge (h4lt x hx)
    have h115 : x ≠ 115 := fun h => (by norm_num : ¬ Nat.Prime 115) (h ▸ hxP)
    have h121 : x ≠ 121 := fun h => (by norm_num : ¬ Nat.Prime 121) (h ▸ hxP)
    omega
  obtain ⟨m5, hm5, h5ge, hc5, h5lt⟩ := hstep T4 1 127 hc4 hT4
  set T5 := T4.erase m5
  have hT5 : ∀ x ∈ T5, 139 ≤ x := fun x hx => by
    have hmem : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))))
    obtain ⟨hxP, hx6, _⟩ := hT x hmem
    have hgt : 127 < x := lt_of_le_of_lt h5ge (h5lt x hx)
    have h133 : x ≠ 133 := fun h => (by norm_num : ¬ Nat.Prime 133) (h ▸ hxP)
    omega
  obtain ⟨m6, hm6⟩ := Finset.card_eq_one.mp hc5
  have h6ge : 139 ≤ m6 := hT5 m6 (by rw [hm6]; exact Finset.mem_singleton_self m6)
  have hprod_eq : ∏ p ∈ T, p = m1 * (m2 * (m3 * (m4 * (m5 * m6)))) := by
    rw [← Finset.mul_prod_erase T (fun x => x) hm1]
    rw [← Finset.mul_prod_erase T1 (fun x => x) hm2]
    rw [← Finset.mul_prod_erase T2 (fun x => x) hm3]
    rw [← Finset.mul_prod_erase T3 (fun x => x) hm4]
    rw [← Finset.mul_prod_erase T4 (fun x => x) hm5]
    change m1 * (m2 * (m3 * (m4 * (m5 * ∏ x ∈ T5, x)))) = _
    rw [hm6, Finset.prod_singleton]
  rw [hprod_eq]
  have hmul56 : 127 * 139 ≤ m5 * m6 := Nat.mul_le_mul h5ge h6ge
  have hmul4 : 109 * (127 * 139) ≤ m4 * (m5 * m6) := Nat.mul_le_mul h4ge hmul56
  have hmul3 : 103 * (109 * (127 * 139)) ≤ m3 * (m4 * (m5 * m6)) := Nat.mul_le_mul h3ge hmul4
  have hmul2 : 97 * (103 * (109 * (127 * 139))) ≤ m2 * (m3 * (m4 * (m5 * m6))) :=
    Nat.mul_le_mul h2ge hmul3
  have hmul1 : 79 * (97 * (103 * (109 * (127 * 139)))) ≤ m1 * (m2 * (m3 * (m4 * (m5 * m6)))) :=
    Nat.mul_le_mul h1ge hmul2
  linarith

private lemma three_dvd_sigma_of_v3_12 {n m : ℕ} {S : Finset ℕ}
    (hn : n < 10 ^ 21) (hn0 : n ≠ 0) (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_odd : ∀ p ∈ S, Odd p) (hS_ge11 : ∀ p ∈ S, 11 ≤ p)
    (hS_ne3 : ∀ p ∈ S, p ≠ 3) (_hS_ne5 : ∀ p ∈ S, p ≠ 5)
    (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (h5_epos : 1 ≤ n.factorization 5) (h5_le2 : n.factorization 5 ≤ 2)
    (hpf_eq : n.primeFactors = insert 3 (insert 5 S))
    (h3_not_ins5 : 3 ∉ insert 5 S) (h5_not_S : 5 ∉ S)
    (hn_fac_prod : n = 3 ^ 12 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hm_fac_prod : m = 3 ^ 11 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 11) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    3 ∣ sigma 1 n := by
  by_contra hnot3
  have hsig_n : sigma 1 n =
      sigma 1 (3 ^ 12) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hn0, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S]
    have hv3 : n.factorization 3 = 12 := by
      have hcop : Nat.Coprime (3 ^ 12) (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
        have h35 : Nat.Coprime 3 (5 ^ n.factorization 5) := (by norm_num : Nat.Coprime 3 5).pow_right _
        have h3P : Nat.Coprime 3 (∏ p ∈ S, p ^ n.factorization p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
        exact (h35.mul_right h3P).pow_left 12
      rw [hn_fac_prod, Nat.factorization_mul (by positivity) (by
        have hP : 0 < ∏ p ∈ S, p ^ n.factorization p :=
          Finset.prod_pos (fun p hp => pow_pos (hS_prime p hp).pos _)
        positivity)]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
        Finsupp.single_eq_same]
      have hnot3_rhs : ¬ 3 ∣ (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
        intro h
        have hcop3 : Nat.Coprime 3 (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) :=
          Nat.Coprime.coprime_dvd_left (dvd_pow_self 3 (by norm_num)) hcop
        exact (by norm_num : ¬ 3 ∣ 1) (hcop3.dvd_of_dvd_mul_left (by simpa using h))
      rw [Nat.factorization_eq_zero_of_not_dvd hnot3_rhs, add_zero]
    rw [hv3]
  -- v_5(n) must be 2
  have ha2 : n.factorization 5 = 2 := by
    by_contra hne2
    have ha1 : n.factorization 5 = 1 := by omega
    apply hnot3
    rw [hsig_n, ha1, pow_one, sigma_five]
    exact ⟨sigma 1 (3 ^ 12) * (2 * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)), by ring⟩
  -- Every p ∈ S has n.factorization p = 1
  have hS_e1 : ∀ p ∈ S, n.factorization p = 1 := fun q hq => by
    by_contra hne1
    have hq2 : 2 ≤ n.factorization q := by have := hS_epos q hq; omega
    have h91 := prod_gt_91_pow_7 hm0 hm_def (by omega) hS_card hS_prime hS_epos hm_fac_prod hsig_m
    have hprod_le : q * ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
      rw [← Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hq,
        ← Finset.mul_prod_erase S (fun p => p) hq]
      have hq_sq : q * q ≤ q ^ n.factorization q := by
        calc q * q = q ^ 2 := by ring
          _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (hS_prime q hq).pos hq2
      have her : ∏ p ∈ S.erase q, p ≤ ∏ p ∈ S.erase q, p ^ n.factorization p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hpm := Finset.mem_of_mem_erase hp
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (hS_prime p hpm).pos (hS_epos p hpm)
      calc q * (q * ∏ p ∈ S.erase q, p) = (q * q) * ∏ p ∈ S.erase q, p := by ring
        _ ≤ q ^ n.factorization q * ∏ p ∈ S.erase q, p ^ n.factorization p :=
          Nat.mul_le_mul hq_sq her
    have hq11 : 11 ≤ q := hS_ge11 q hq
    have hn_lb_nat : 3 ^ 12 * (25 * (11 * ∏ p ∈ S, p)) ≤ n := by
      rw [hn_fac_prod, ha2]
      have h25 : 5 ^ 2 = 25 := by norm_num
      rw [h25]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hq11).trans hprod_le))
    have hn_lb_real : (3 ^ 12 * 25 * 11 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
      have h : ((3 ^ 12 * (25 * (11 * ∏ p ∈ S, p)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lb_nat
      push_cast at h
      linarith
    have h91_mul : (3 ^ 12 * 25 * 11 : ℝ) * (91 : ℝ) ^ (7 : ℕ) <
        (3 ^ 12 * 25 * 11 : ℝ) * ∏ p ∈ S, (p : ℝ) :=
      mul_lt_mul_of_pos_left h91 (by positivity)
    have hn_lt : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
    have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 12 * 25 * 11 : ℝ) * (91 : ℝ) ^ (7 : ℕ) := by norm_num
    linarith
  -- Every p ∈ S satisfies p % 6 = 1 and 13 ≤ p
  have hS_mod6 : ∀ p ∈ S, p % 6 = 1 ∧ 13 ≤ p := fun p hp => by
    have hnot3p : ¬ 3 ∣ (p + 1) := by
      intro h3p1
      apply hnot3
      have hsig_p : sigma 1 (p ^ n.factorization p) = p + 1 := by
        rw [hS_e1 p hp, sigma_one_apply_prime_pow (hS_prime p hp)]
        simp [Finset.sum_range_succ, add_comm]
      have hdvd_prod : p + 1 ∣ ∏ q ∈ S, sigma 1 (q ^ n.factorization q) := by
        rw [← hsig_p]
        exact Finset.dvd_prod_of_mem _ hp
      rw [hsig_n]
      exact (h3p1.trans hdvd_prod).mul_left _ |>.mul_left _
    have hnot3_dvd : ¬ 3 ∣ p := fun h =>
      hS_ne3 p hp ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hS_prime p hp)).mp h).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hnot3p hnot3_dvd
    have hpo := hS_odd p hp
    have h11 := hS_ge11 p hp
    obtain ⟨k, hk⟩ := hpo
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> (clear * - hnot3p hnot3_dvd hk h11 hm; omega)
  -- Common real bounds for case dispatch on p1 = min(S)
  have hprod_lt := prod_one_add_inv_lt_of_v5_ge2 hm0 hm_def (by omega) hS_prime hS_epos hm_fac_prod hsig_m
  have hn_eq_prod : n = 3 ^ 12 * 25 * ∏ p ∈ S, p := by
    rw [hn_fac_prod, ha2]
    have hP : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [hS_e1 p hp, pow_one]
    rw [hP]
    ring
  have hn_lb_real : (3 ^ 12 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have h : ((3 ^ 12 * 25 * ∏ p ∈ S, p : ℕ) : ℝ) ≤ (n : ℝ) := by rw [← hn_eq_prod]
    push_cast at h
    linarith
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let p1 := S.min' hSne
  have hp1_mem : p1 ∈ S := Finset.min'_mem S hSne
  have hp1_P : p1.Prime := hS_prime p1 hp1_mem
  have ⟨hp1_6, hp1_13⟩ := hS_mod6 p1 hp1_mem
  by_cases hp1_small : p1 < 67
  · have h25 : p1 ≠ 25 := fun h => (by norm_num : ¬ Nat.Prime 25) (h ▸ hp1_P)
    have h49 : p1 ≠ 49 := fun h => (by norm_num : ¬ Nat.Prime 49) (h ▸ hp1_P)
    have h55 : p1 ≠ 55 := fun h => (by norm_num : ¬ Nat.Prime 55) (h ▸ hp1_P)
    have hcases : p1 = 13 ∨ p1 = 19 ∨ p1 = 31 ∨ p1 = 37 ∨ p1 = 43 ∨ p1 = 61 := by omega
    rcases hcases with h13 | h19 | h31 | h37 | h43 | h61
    · -- p1 = 13: immediate abundancy contradiction
      have hsplit : ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) =
          ((1 : ℝ) + 1 / (p1 : ℝ)) * ∏ p ∈ S.erase p1, ((1 : ℝ) + 1 / (p : ℝ)) :=
        (Finset.mul_prod_erase S (fun p => (1 : ℝ) + 1 / (p : ℝ)) hp1_mem).symm
      have h1le : (1 : ℝ) ≤ ∏ p ∈ S.erase p1, ((1 : ℝ) + 1 / (p : ℝ)) :=
        Finset.one_le_prod fun p _ => by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith
      rw [hsplit, h13] at hprod_lt
      rw [h13] at h1le
      have hpos : (0 : ℝ) ≤ ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) * ((1 : ℝ) + 1 / (13 : ℝ)) := by
        positivity
      have h2 := mul_le_mul_of_nonneg_left h1le hpos
      rw [mul_one, mul_assoc] at h2
      norm_num at h2 hprod_lt
      linarith
    · exact contra_p1_amgm (M := 278) hn hp1_mem (by norm_num) hS_card hS_prime hprod_lt hn_lb_real
        (by rw [h19]; norm_num) (by rw [h19]; norm_num)
    · exact contra_p1_amgm (M := 143) hn hp1_mem (by norm_num) hS_card hS_prime hprod_lt hn_lb_real
        (by rw [h31]; norm_num) (by rw [h31]; norm_num)
    · exact contra_p1_amgm (M := 127) hn hp1_mem (by norm_num) hS_card hS_prime hprod_lt hn_lb_real
        (by rw [h37]; norm_num) (by rw [h37]; norm_num)
    · exact contra_p1_amgm (M := 118) hn hp1_mem (by norm_num) hS_card hS_prime hprod_lt hn_lb_real
        (by rw [h43]; norm_num) (by rw [h43]; norm_num)
    · exact contra_p1_amgm (M := 10357 / 100) hn hp1_mem (by norm_num) hS_card hS_prime hprod_lt hn_lb_real
        (by rw [h61]; norm_num) (by rw [h61]; norm_num)
  · have hp1_67 : 67 ≤ p1 := by omega
    set T1 := S.erase p1
    have hT1_card : T1.card = 6 := by rw [Finset.card_erase_of_mem hp1_mem, hS_card]
    have hT1_ne : T1.Nonempty := Finset.card_pos.mp (by omega)
    let p2 := T1.min' hT1_ne
    have hp2_mem1 : p2 ∈ T1 := Finset.min'_mem T1 hT1_ne
    have hp2_memS : p2 ∈ S := Finset.mem_of_mem_erase hp2_mem1
    have hp2_gt : p1 < p2 := by
      have hne := (Finset.mem_erase.mp hp2_mem1).1
      have hle := Finset.min'_le S p2 hp2_memS
      omega
    have ⟨hp2_6, _⟩ := hS_mod6 p2 hp2_memS
    by_cases h67_73 : p1 = 67 ∧ p2 = 73
    · -- 5-prime AM-GM on T2 = T1.erase p2 with M = 110
      set T2 := T1.erase p2
      have hT2_card : T2.card = 5 := by rw [Finset.card_erase_of_mem hp2_mem1, hT1_card]
      have hsplit_ab : ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) =
          ((1 : ℝ) + 1 / (p1 : ℝ)) * (((1 : ℝ) + 1 / (p2 : ℝ)) * ∏ p ∈ T2, ((1 : ℝ) + 1 / (p : ℝ))) := by
        rw [← Finset.mul_prod_erase S (fun p => (1 : ℝ) + 1 / (p : ℝ)) hp1_mem,
          ← Finset.mul_prod_erase T1 (fun p => (1 : ℝ) + 1 / (p : ℝ)) hp2_mem1]
      have hsplit_p : ∏ p ∈ S, (p : ℝ) = (p1 : ℝ) * ((p2 : ℝ) * ∏ p ∈ T2, (p : ℝ)) := by
        rw [← Finset.mul_prod_erase S (fun p => (p : ℝ)) hp1_mem,
          ← Finset.mul_prod_erase T1 (fun p => (p : ℝ)) hp2_mem1]
      have hsum_le := one_add_sum_le_prod_one_add T2 (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
      have hsum_lt : ∑ p ∈ T2, (1 : ℝ) / (p : ℝ) < (5 : ℝ) / 110 := by
        rw [hsplit_ab, h67_73.1, h67_73.2] at hprod_lt
        have hpos : (0 : ℝ) ≤ ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) *
            ((1 : ℝ) + 1 / (67 : ℝ)) * ((1 : ℝ) + 1 / (73 : ℝ)) := by positivity
        have h1 : ((265720 : ℝ) / 177147) * ((31 : ℝ) / 25) *
            ((1 : ℝ) + 1 / (67 : ℝ)) * ((1 : ℝ) + 1 / (73 : ℝ)) *
            (1 + ∑ p ∈ T2, (1 : ℝ) / (p : ℝ)) < 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsum_le hpos
          linarith
        linarith
      have h110 : (110 : ℝ) ^ (5 : ℕ) < ∏ p ∈ T2, (p : ℝ) :=
        amgm_prod_gt (by omega) (by norm_num) hT2_card
          (fun p hp => (hS_prime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).pos) hsum_lt
      have hmul : (3 ^ 12 * 25 : ℝ) * (67 : ℝ) * (73 : ℝ) * (110 : ℝ) ^ (5 : ℕ) <
          (3 ^ 12 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) := by
        have hpos : (0 : ℝ) < (3 ^ 12 * 25 : ℝ) * (67 : ℝ) * (73 : ℝ) := by positivity
        have h := mul_lt_mul_of_pos_left h110 hpos
        rw [hsplit_p, h67_73.1, h67_73.2]
        push_cast
        linarith
      have hn_lt : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
      have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 12 * 25 : ℝ) * (67 : ℝ) * (73 : ℝ) * (110 : ℝ) ^ (5 : ℕ) := by
        norm_num
      linarith
    · -- All 6 elements of T1 are prime, ≡ 1 (mod 6), and ≥ 79
      have hT1_ge79 : ∀ q ∈ T1, q.Prime ∧ q % 6 = 1 ∧ 79 ≤ q := fun q hq => by
        have hqS := Finset.mem_of_mem_erase hq
        have hq_ge_p2 : p2 ≤ q := Finset.min'_le T1 q hq
        have ⟨hq6, _⟩ := hS_mod6 q hqS
        refine ⟨hS_prime q hqS, hq6, ?_⟩
        by_cases h67 : p1 = 67
        · have hp2_ne73 : p2 ≠ 73 := fun h73 => h67_73 ⟨h67, h73⟩
          omega
        · omega
      have hprod_T1 : 79 * 97 * 103 * 109 * 127 * 139 ≤ ∏ q ∈ T1, q :=
        prod_six_primes_1mod6_ge79 T1 hT1_card hT1_ge79
      have hprod_S : 67 * (79 * 97 * 103 * 109 * 127 * 139) ≤ ∏ q ∈ S, q := by
        rw [← Finset.mul_prod_erase S (fun x => x) hp1_mem]
        exact Nat.mul_le_mul hp1_67 hprod_T1
      have hmul : 3 ^ 12 * 25 * (67 * (79 * 97 * 103 * 109 * 127 * 139)) ≤ n := by
        rw [hn_eq_prod]
        exact Nat.mul_le_mul_left _ hprod_S
      have hbig : 10 ^ 21 ≤ 3 ^ 12 * 25 * (67 * (79 * 97 * 103 * 109 * 127 * 139)) := by norm_num
      exact not_lt_of_ge (hbig.trans hmul) hn

/- Ternary base coverage for `S(k) = {3^i, 5 * 3^i : 0 ≤ i ≤ k}` -/

private def baseSet (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (fun i => 3 ^ i) ∪
    (Finset.range (k + 1)).image (fun i => 5 * 3 ^ i)

private lemma baseSet_subset_divisors (k : ℕ) : baseSet k ⊆ (3 ^ k * 5).divisors := by
  intro x hx
  simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rw [Nat.mem_divisors]
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨?_, by positivity⟩
    exact (Nat.pow_dvd_pow 3 (by omega)).trans (dvd_mul_right (3 ^ k) 5)
  · refine ⟨?_, by positivity⟩
    have h3 : 3 ^ i ∣ 3 ^ k := Nat.pow_dvd_pow 3 (by omega)
    rw [mul_comm (3 ^ k) 5]
    exact Nat.mul_dvd_mul_left 5 h3

private lemma baseSet_succ_subset (k : ℕ) :
    ({1, 5} : Finset ℕ) ⊆ baseSet (k + 1) ∧
    (baseSet k).image (3 * ·) ⊆ baseSet (k + 1) := by
  constructor
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, by omega, by norm_num⟩
    · exact Or.inr ⟨0, by omega, by norm_num⟩
  · intro x hx
    simp only [Finset.mem_image, baseSet, Finset.mem_union, Finset.mem_range] at hx ⊢
    rcases hx with ⟨y, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩

private lemma disjoint_15_mul3 (T : Finset ℕ) (S0 : Finset ℕ) (hS0 : S0 ⊆ ({1, 5} : Finset ℕ)) :
    Disjoint S0 (T.image (3 * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hx15 := hS0 hx1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx15
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
  omega

private lemma sum_image_mul3 (T : Finset ℕ) :
    (T.image (3 * ·)).sum id = 3 * T.sum id := by
  have hinj : Function.Injective (fun x : ℕ => 3 * x) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  change ∑ x ∈ T, 3 * x = 3 * ∑ x ∈ T, x
  rw [← Finset.mul_sum]

private lemma baseSet_cover_inv (k : ℕ) :
    ∀ w < 4 * 3 ^ k,
      (∃ T ⊆ baseSet k, T.sum id = w) ∨ (2 ≤ w ∧ ∃ T ⊆ baseSet k, T.sum id = w - 2) := by
  induction k with
  | zero =>
    intro w hw
    have h1 : (1 : ℕ) ∈ baseSet 0 := by
      simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨0, by omega, by norm_num⟩
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨∅, Finset.empty_subset _, by simp⟩
    · exact Or.inl ⟨{1}, Finset.singleton_subset_iff.mpr h1, by simp⟩
    · exact Or.inr ⟨by omega, ∅, Finset.empty_subset _, by simp⟩
    · exact Or.inr ⟨by omega, {1}, Finset.singleton_subset_iff.mpr h1, by simp⟩
  | succ k ih =>
    intro w hw
    obtain ⟨h15_sub, h3_sub⟩ := baseSet_succ_subset k
    have hq_lt : w / 3 < 4 * 3 ^ k := by rw [pow_succ] at hw; omega
    set q := w / 3
    set r := w % 3
    have hqr : 3 * q + r = w := Nat.div_add_mod w 3
    have hr_lt : r < 3 := Nat.mod_lt w (by omega)
    have h15_1 : ({1} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
    have h15_5 : ({5} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
    have h15_0 : (∅ : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := Finset.empty_subset _
    have lift : ∀ (S0 : Finset ℕ) (T : Finset ℕ), S0 ⊆ ({1, 5} : Finset ℕ) → T ⊆ baseSet k →
        (S0 ∪ T.image (3 * ·)) ⊆ baseSet (k + 1) ∧
          (S0 ∪ T.image (3 * ·)).sum id = S0.sum id + 3 * T.sum id := by
      intro S0 T hS0 hT
      refine ⟨Finset.union_subset (hS0.trans h15_sub) ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
      rw [Finset.sum_union (disjoint_15_mul3 T S0 hS0), sum_image_mul3]
    rcases ih q hq_lt with ⟨T, hT, hsum⟩ | ⟨hq2, T, hT, hsum⟩
    · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr | hr | hr
      · obtain ⟨hsub, hs⟩ := lift ∅ T h15_0 hT
        rw [hsum] at hs
        exact Or.inl ⟨_, hsub, by simp only [Finset.sum_empty, zero_add] at hs; omega⟩
      · obtain ⟨hsub, hs⟩ := lift {1} T h15_1 hT
        have h1sum : ({1} : Finset ℕ).sum id = 1 := by decide
        rw [h1sum, hsum] at hs
        exact Or.inl ⟨_, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift ∅ T h15_0 hT
        rw [hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by simp only [Finset.sum_empty, zero_add] at hs; omega⟩
    · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr | hr | hr
      · obtain ⟨hsub, hs⟩ := lift {1, 5} T (Finset.Subset.refl _) hT
        have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
        rw [h15sum, hsum] at hs
        exact Or.inl ⟨_, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift {5} T h15_5 hT
        have h5sum : ({5} : Finset ℕ).sum id = 5 := by decide
        rw [h5sum, hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift {1, 5} T (Finset.Subset.refl _) hT
        have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
        rw [h15sum, hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by omega⟩

private def Covers3 (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ z ≤ L, 3 ∣ z → ∃ T ⊆ D, T.sum id = z

private lemma baseSet_covers3 (k : ℕ) :
    Covers3 (baseSet (k + 1)) (4 * 3 ^ (k + 1) - 3) := by
  intro z hz h3z
  obtain ⟨q, rfl⟩ := h3z
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hq_lt : q < 4 * 3 ^ k := by rw [pow_succ] at hz; omega
  obtain ⟨h15_sub, h3_sub⟩ := baseSet_succ_subset k
  rcases baseSet_cover_inv k q hq_lt with ⟨T, hT, hsum⟩ | ⟨hq2, T, hT, hsum⟩
  · refine ⟨T.image (3 * ·), (Finset.image_subset_image hT).trans h3_sub, ?_⟩
    rw [sum_image_mul3, hsum]
  · refine ⟨{1, 5} ∪ T.image (3 * ·),
      Finset.union_subset h15_sub ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
    rw [Finset.sum_union (disjoint_15_mul3 T {1, 5} (Finset.Subset.refl _)), sum_image_mul3, hsum]
    have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
    rw [h15sum]
    omega

private lemma baseSet_covers3_12 : Covers3 (baseSet 12) 2125761 := by
  have h := baseSet_covers3 11
  have h2 : 4 * 3 ^ (11 + 1) - 3 = 2125761 := by norm_num
  rw [h2] at h
  exact h

/- Prime-power divisor-chain lifting for `Covers3` -/

private lemma covers3_mul_prime_pow {u p e L : ℕ} (hp : p.Prime) (hu0 : 0 < u) (hpu : ¬ p ∣ u)
    (hD : Covers3 u.divisors L) (hpL : 3 * p - 3 ≤ L) :
    Covers3 (u * p ^ e).divisors (L * p ^ e) := by
  induction e with
  | zero => simpa using hD
  | succ e ih =>
    intro z hz h3z
    obtain ⟨k, rfl⟩ := h3z
    let q := k / p
    let r := k % p
    have hqr : p * q + r = k := Nat.div_add_mod k p
    have hr_lt : r < p := Nat.mod_lt k hp.pos
    have h3r_le : 3 * r ≤ L := by omega
    have h3q_le : 3 * q ≤ L * p ^ e := by
      have h1 : p * (3 * q) ≤ p * (L * p ^ e) := by
        calc p * (3 * q) = 3 * (p * q) := by ring
          _ ≤ 3 * (p * q + r) := by omega
          _ = 3 * k := by rw [hqr]
          _ ≤ L * p ^ (e + 1) := hz
          _ = p * (L * p ^ e) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left h1 hp.pos
    obtain ⟨T1, hT1, hsum1⟩ := ih (3 * q) h3q_le ⟨q, rfl⟩
    obtain ⟨T2, hT2, hsum2⟩ := hD (3 * r) h3r_le ⟨r, rfl⟩
    let T1' := T1.image (p * ·)
    have hup_ne : u * p ^ (e + 1) ≠ 0 := mul_ne_zero (Nat.ne_of_gt hu0) (pow_ne_zero _ hp.ne_zero)
    have hT1'_sub : T1' ⊆ (u * p ^ (e + 1)).divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hT1 hd)
      rw [Nat.mem_divisors]
      refine ⟨?_, hup_ne⟩
      have : p * d ∣ p * (u * p ^ e) := Nat.mul_dvd_mul_left p hd_dvd
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
    have hT2_sub : T2 ⊆ (u * p ^ (e + 1)).divisors := by
      intro x hx
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hT2 hx)
      rw [Nat.mem_divisors]
      exact ⟨hd_dvd.trans (dvd_mul_right u _), hup_ne⟩
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
      exact hpu ((dvd_mul_right p d).trans hxu)
    have hsum1' : T1'.sum id = p * (3 * q) := by
      have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change ∑ d ∈ T1, p * d = p * (3 * q)
      rw [← Finset.mul_sum]
      change p * T1.sum id = p * (3 * q)
      rw [hsum1]
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hsum1', hsum2]
    have : p * (3 * q) + 3 * r = 3 * (p * q + r) := by ring
    rw [this, hqr]

private lemma covers3_mul_finset_prime_pow (S : Finset ℕ) (f : ℕ → ℕ) {u0 L0 : ℕ}
    (hu0 : 0 < u0) (hD0 : Covers3 u0.divisors L0)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_cop : ∀ p ∈ S, ¬ p ∣ u0)
    (hS_bound : ∀ p ∈ S, 3 * p - 3 ≤ L0) :
    Covers3 (u0 * ∏ p ∈ S, p ^ f p).divisors (L0 * ∏ p ∈ S, p ^ f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hD0
  | insert q T hqT ih =>
    have hqP : q.Prime := hS_prime q (Finset.mem_insert_self q T)
    have hTP : ∀ p ∈ T, p.Prime := fun p hp => hS_prime p (Finset.mem_insert_of_mem hp)
    have hTcop : ∀ p ∈ T, ¬ p ∣ u0 := fun p hp => hS_cop p (Finset.mem_insert_of_mem hp)
    have hTbound : ∀ p ∈ T, 3 * p - 3 ≤ L0 := fun p hp => hS_bound p (Finset.mem_insert_of_mem hp)
    have ih' := ih hTP hTcop hTbound
    have hprod_pos : 0 < ∏ p ∈ T, p ^ f p :=
      Finset.prod_pos (fun p hp => pow_pos (hTP p hp).pos _)
    have hq_not_dvd : ¬ q ∣ (u0 * ∏ p ∈ T, p ^ f p) := by
      intro hdvd
      rcases hqP.dvd_mul.mp hdvd with h1 | h2
      · exact hS_cop q (Finset.mem_insert_self q T) h1
      · obtain ⟨p, hpT, hqp⟩ := (hqP.prime.dvd_finsetProd_iff _).mp h2
        have hqp' := hqP.dvd_of_dvd_pow hqp
        have heq := (Nat.prime_dvd_prime_iff_eq hqP (hTP p hpT)).mp hqp'
        exact hqT (heq ▸ hpT)
    have hq_le : 3 * q - 3 ≤ L0 * ∏ p ∈ T, p ^ f p := by
      calc 3 * q - 3 ≤ L0 := hS_bound q (Finset.mem_insert_self q T)
        _ = L0 * 1 := (mul_one L0).symm
        _ ≤ L0 * ∏ p ∈ T, p ^ f p := Nat.mul_le_mul_left L0 hprod_pos
    have hstep := covers3_mul_prime_pow (e := f q) hqP (Nat.mul_pos hu0 hprod_pos) hq_not_dvd ih' hq_le
    rw [Finset.prod_insert hqT]
    have heq1 : u0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = u0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    have heq2 : L0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = L0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    rw [heq1, heq2]
    exact hstep

private lemma prod_odd_ge_of_card (k : ℕ) :
    ∀ (T : Finset ℕ) (a : ℕ), T.card = k → (∀ x ∈ T, Odd x) → (∀ x ∈ T, a ≤ x) →
      ∏ i ∈ Finset.range k, (a + 2 * i) ≤ ∏ x ∈ T, x := by
  induction k with
  | zero =>
    intro T a hcard _ _
    simp [Finset.card_eq_zero.mp hcard]
  | succ k ih =>
    intro T a hcard hodd hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.min' hne
    have hm_mem : m ∈ T := Finset.min'_mem T hne
    have hm_ge : a ≤ m := hge m hm_mem
    have hm_odd : Odd m := hodd m hm_mem
    have hcard' : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hodd' : ∀ x ∈ T.erase m, Odd x := fun x hx => hodd x (Finset.mem_of_mem_erase hx)
    have hge' : ∀ x ∈ T.erase m, a + 2 ≤ x := by
      intro x hx
      have hne_xm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hm_le : m ≤ x := Finset.min'_le T x (Finset.mem_of_mem_erase hx)
      obtain ⟨r, hr⟩ := hm_odd
      obtain ⟨s, hs⟩ := hodd' x hx
      omega
    have ih' := ih (T.erase m) (a + 2) hcard' hodd' hge'
    rw [Finset.prod_range_succ']
    have hshift : ∏ i ∈ Finset.range k, (a + 2 * (i + 1)) = ∏ i ∈ Finset.range k, (a + 2 + 2 * i) := by
      refine Finset.prod_congr rfl fun i _ => by omega
    rw [hshift, mul_zero, add_zero, mul_comm, ← Finset.mul_prod_erase T (fun x => x) hm_mem]
    exact Nat.mul_le_mul hm_ge ih'

private lemma prod_five_odd : ∏ i ∈ Finset.range 5, (11 + 2 * i) = 692835 := by
  norm_num [Finset.prod_range_succ]

private lemma prod_six_odd : ∏ i ∈ Finset.range 6, (11 + 2 * i) = 14549535 := by
  norm_num [Finset.prod_range_succ]

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro n hn hodd hab hprim h3 hcard h5 hn7 hv3
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    have : 0 < 0 := hab
    omega
  obtain ⟨m, hm_eq⟩ := h3
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm_eq
    exact hn0 hm_eq
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := sigma_lt_two_mul_of_deficient (hprim m hm_prop)
  -- Compare factorizations of n and m
  have hfac_n : n.factorization = (3 : ℕ).factorization + m.factorization := by
    rw [hm_eq]
    exact Nat.factorization_mul (by norm_num) hm0
  have hm_v3 : m.factorization 3 = 11 := by
    have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by norm_num)
    have h := congrFun (congrArg DFunLike.coe hfac_n) 3
    simp only [Finsupp.add_apply, h33, hv3] at h
    omega
  have hm_vp : ∀ p, p ≠ 3 → m.factorization p = n.factorization p := by
    intro p hp3
    have h3p : (3 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization (by norm_num)]
      exact Finsupp.single_eq_of_ne hp3
    have h := congrFun (congrArg DFunLike.coe hfac_n) p
    simp only [Finsupp.add_apply, h3p, zero_add] at h
    omega
  have hm_pf : m.primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hm0, Nat.mem_primeFactors_of_ne_zero hn0]
    by_cases hp3 : p = 3
    · subst hp3
      constructor
      · intro _; exact ⟨by norm_num, ⟨m, hm_eq⟩⟩
      · intro _; exact ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega)⟩
    · constructor
      · intro ⟨hp, hpd⟩
        exact ⟨hp, hpd.trans ⟨3, by omega⟩⟩
      · intro ⟨hp, hpd⟩
        have hpos : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpd
        have hmpos : 0 < m.factorization p := by rw [hm_vp p hp3]; exact hpos
        exact ⟨hp, Nat.dvd_of_factorization_pos hmpos.ne'⟩
  -- Split primeFactors into {3, 5} and S (card 7)
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, ⟨m, hm_eq⟩⟩
  have h5_mem : 5 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, h5⟩
  set S : Finset ℕ := (n.primeFactors.erase 3).erase 5
  have h5_mem_e3 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩
  have h3_not_S : 3 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have h5_not_S : 5 ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hS_card : S.card = 7 := by
    rw [Finset.card_erase_of_mem h5_mem_e3, Finset.card_erase_of_mem h3_mem, hcard]
  have hpf_eq : n.primeFactors = insert 3 (insert 5 S) := by
    ext p
    simp only [S, Finset.mem_insert, Finset.mem_erase]
    by_cases h3p : p = 3
    · subst h3p; simp [h3_mem]
    · by_cases h5p : p = 5
      · subst h5p; simp [h5_mem]
      · simp [h3p, h5p]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp => by
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have ⟨hpP, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hn0).mp hmem
    exact (hpP.dvd_iff_one_le_factorization hn0).mp hpd
  have hS_ne3 : ∀ p ∈ S, p ≠ 3 := fun p hp h => h3_not_S (h ▸ hp)
  have hS_ne5 : ∀ p ∈ S, p ≠ 5 := fun p hp h => h5_not_S (h ▸ hp)
  have h5_epos : 1 ≤ n.factorization 5 :=
    ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hn0).mp h5
  have h3_not_ins5 : 3 ∉ insert 5 S := by simp [h3_not_S]
  have hS_odd : ∀ p ∈ S, Odd p := fun p hp => by
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpd : p ∣ n := ((Nat.mem_primeFactors_of_ne_zero hn0).mp hmem).2
    exact Odd.of_dvd_nat hodd hpd
  have hS_ge11 : ∀ p ∈ S, 11 ≤ p := fun p hp => by
    have hpP : p.Prime := hS_prime p hp
    have hpo : Odd p := hS_odd p hp
    have hne3 : p ≠ 3 := hS_ne3 p hp
    have hne5 : p ≠ 5 := hS_ne5 p hp
    have hne7 : p ≠ 7 := by
      intro h7
      have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      exact hn7 (h7 ▸ ((Nat.mem_primeFactors_of_ne_zero hn0).mp hmem).2)
    have h2le : 2 ≤ p := hpP.two_le
    obtain ⟨k, hk⟩ := hpo
    have hne9 : p ≠ 9 := by intro h9; rw [h9] at hpP; exact (by norm_num : ¬ Nat.Prime 9) hpP
    omega
  have hn_fac_prod : n = 3 ^ 12 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hv3] at h
    exact h.symm
  have hm_fac_prod : m = 3 ^ 11 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)] at h
    have hprod : ∏ p ∈ S, p ^ m.factorization p = ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
    rw [hprod] at h
    exact h.symm
  have hsig_m : sigma 1 m =
      sigma 1 (3 ^ 11) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hm0, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)]
    congr 2
    exact Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
  -- Step 1: Bound `n.factorization 5 ≤ 2` and prove `3 ∣ sigma 1 n`
  have h5_le2 : n.factorization 5 ≤ 2 :=
    v5_le_two_of_v3_12 hn hm0 hm_def hS_card hS_prime hS_epos hn_fac_prod hm_fac_prod hsig_m
  have h3_sig_n : 3 ∣ sigma 1 n :=
    three_dvd_sigma_of_v3_12 hn hn0 hm0 hm_def hS_card hS_prime hS_odd hS_ge11 hS_ne3 hS_ne5
      hS_epos h5_epos h5_le2 hpf_eq h3_not_ins5 h5_not_S hn_fac_prod hm_fac_prod hsig_m
  -- Step 2: Ordered `Covers3` lifting from `u0 = 3^12 * 5^a` by peeling `pmax = max(S)`
  set u0 := 3 ^ 12 * 5 ^ n.factorization 5
  have hu0_pos : 0 < u0 := by positivity
  have hD0 : Covers3 u0.divisors 2125761 := by
    intro z hz h3z
    obtain ⟨T, hT, hsum⟩ := baseSet_covers3_12 z hz h3z
    have h3125_dvd : 3 ^ 12 * 5 ∣ u0 :=
      Nat.mul_dvd_mul_left (3 ^ 12) (dvd_pow_self 5 (by omega))
    refine ⟨T, ?_, hsum⟩
    intro x hx
    have hx' := Nat.mem_divisors.mp (baseSet_subset_divisors 12 (hT hx))
    exact Nat.mem_divisors.mpr ⟨hx'.1.trans h3125_dvd, Nat.ne_of_gt hu0_pos⟩
  have hS_cop_u0 : ∀ p ∈ S, ¬ p ∣ u0 := fun p hp hdvd => by
    have hpP := hS_prime p hp
    rcases hpP.dvd_mul.mp hdvd with h1 | h2
    · exact hS_ne3 p hp ((Nat.prime_dvd_prime_iff_eq hpP (by norm_num)).mp (hpP.dvd_of_dvd_pow h1))
    · exact hS_ne5 p hp ((Nat.prime_dvd_prime_iff_eq hpP (by norm_num)).mp (hpP.dvd_of_dvd_pow h2))
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let pmax := S.max' hSne
  have hpmax_mem : pmax ∈ S := Finset.max'_mem S hSne
  set S' := S.erase pmax
  have hS'_card : S'.card = 6 := by rw [Finset.card_erase_of_mem hpmax_mem, hS_card]
  have hS'_bound : ∀ p ∈ S', 3 * p - 3 ≤ 2125761 := fun p hp => by
    have hpS := Finset.mem_of_mem_erase hp
    have hcard_er : (S'.erase p).card = 5 := by rw [Finset.card_erase_of_mem hp, hS'_card]
    have hprod_er : ∏ i ∈ Finset.range 5, (11 + 2 * i) ≤ ∏ q ∈ S'.erase p, q :=
      prod_odd_ge_of_card 5 (S'.erase p) 11 hcard_er
        (fun q hq => hS_odd q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))
        (fun q hq => hS_ge11 q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))
    rw [prod_five_odd] at hprod_er
    have hp_le_max : p ≤ pmax := Finset.le_max' S p hpS
    have hprod_S : p * p * 692835 ≤ ∏ q ∈ S, q := by
      rw [← Finset.mul_prod_erase S (fun x => x) hpmax_mem,
        ← Finset.mul_prod_erase S' (fun x => x) hp]
      have h1 : p * (p * 692835) ≤ pmax * (p * ∏ q ∈ S'.erase p, q) :=
        Nat.mul_le_mul hp_le_max (Nat.mul_le_mul_left p hprod_er)
      linarith
    have hprod_le_P : ∏ q ∈ S, q ≤ ∏ q ∈ S, q ^ n.factorization q := by
      refine Finset.prod_le_prod' fun q hq => ?_
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (hS_prime q hq).pos (hS_epos q hq)
    have h5_le : 5 ≤ 5 ^ n.factorization 5 := by
      calc (5 : ℕ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5_epos
    have hmul_le : 3 ^ 12 * 5 * (p * p * 692835) ≤ n := by
      rw [hn_fac_prod]
      have h1 : 3 ^ 12 * (5 * (p * p * 692835)) ≤
          3 ^ 12 * (5 ^ n.factorization 5 * ∏ q ∈ S, q ^ n.factorization q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h5_le (hprod_S.trans hprod_le_P))
      linarith
    have hlt : 531441 * 5 * (p * p * 692835) < 1000000000000000000000 := by
      have h312 : (3 ^ 12 : ℕ) = 531441 := by norm_num
      have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
      rw [← h312, ← h1021]
      exact lt_of_le_of_lt hmul_le hn
    have hp_ub : p ≤ 25000 := by
      by_contra hgt
      have hge : 25001 ≤ p := by omega
      have hsq : 25001 * 25001 ≤ p * p := Nat.mul_le_mul hge hge
      have : 531441 * 5 * (25001 * 25001 * 692835) ≤ 531441 * 5 * (p * p * 692835) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
      have hbig : 1000000000000000000000 ≤ 531441 * 5 * (25001 * 25001 * 692835) := by norm_num
      linarith
    clear * - hp_ub
    omega
  set P' := ∏ p ∈ S', p ^ n.factorization p
  set P := ∏ p ∈ S, p ^ n.factorization p
  have hP_eq : P = pmax ^ n.factorization pmax * P' :=
    (Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hpmax_mem).symm
  have hD_S' : Covers3 (u0 * P').divisors (2125761 * P') :=
    covers3_mul_finset_prime_pow S' n.factorization hu0_pos hD0
      (fun p hp => hS_prime p (Finset.mem_of_mem_erase hp))
      (fun p hp => hS_cop_u0 p (Finset.mem_of_mem_erase hp))
      hS'_bound
  have hP'_ge : 14549535 ≤ P' := by
    have hprod_S' : ∏ i ∈ Finset.range 6, (11 + 2 * i) ≤ ∏ q ∈ S', q :=
      prod_odd_ge_of_card 6 S' 11 hS'_card
        (fun q hq => hS_odd q (Finset.mem_of_mem_erase hq))
        (fun q hq => hS_ge11 q (Finset.mem_of_mem_erase hq))
    rw [prod_six_odd] at hprod_S'
    have hle : ∏ q ∈ S', q ≤ P' := by
      refine Finset.prod_le_prod' fun q hq => ?_
      have hqS := Finset.mem_of_mem_erase hq
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (hS_prime q hqS).pos (hS_epos q hqS)
    exact hprod_S'.trans hle
  have hpmax_bound : 3 * pmax - 3 ≤ 2125761 * P' := by
    have h5_le : 5 ≤ 5 ^ n.factorization 5 := by
      calc (5 : ℕ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5_epos
    have hpmax_le_pow : pmax ≤ pmax ^ n.factorization pmax := by
      calc pmax = pmax ^ 1 := (pow_one pmax).symm
        _ ≤ pmax ^ n.factorization pmax :=
          Nat.pow_le_pow_right (hS_prime pmax hpmax_mem).pos (hS_epos pmax hpmax_mem)
    have hmul_le : 3 ^ 12 * 5 * (pmax * 14549535) ≤ n := by
      rw [hn_fac_prod]
      have hP_lb : pmax * 14549535 ≤ P := by
        rw [hP_eq]; exact Nat.mul_le_mul hpmax_le_pow hP'_ge
      have h1 : 3 ^ 12 * (5 * (pmax * 14549535)) ≤
          3 ^ 12 * (5 ^ n.factorization 5 * P) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h5_le hP_lb)
      linarith
    have hlt : 531441 * 5 * (pmax * 14549535) < 1000000000000000000000 := by
      have h312 : (3 ^ 12 : ℕ) = 531441 := by norm_num
      have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
      rw [← h312, ← h1021]
      exact lt_of_le_of_lt hmul_le hn
    have h1 : pmax ≤ 26000000 := by
      clear * - hlt
      omega
    have h2 : 2125761 * 14549535 ≤ 2125761 * P' := Nat.mul_le_mul_left _ hP'_ge
    have h3 : 3 * 26000000 ≤ 2125761 * 14549535 := by norm_num
    clear * - h1 h2 h3
    omega
  have hpmax_not_dvd : ¬ pmax ∣ (u0 * P') := by
    intro hdvd
    have hpP := hS_prime pmax hpmax_mem
    rcases hpP.dvd_mul.mp hdvd with h1 | h2
    · exact hS_cop_u0 pmax hpmax_mem h1
    · obtain ⟨p, hpS', hqp⟩ := (hpP.prime.dvd_finsetProd_iff _).mp h2
      have hqp' := hpP.dvd_of_dvd_pow hqp
      have heq := (Nat.prime_dvd_prime_iff_eq hpP (hS_prime p (Finset.mem_of_mem_erase hpS'))).mp hqp'
      exact (Finset.mem_erase.mp hpS').1 heq.symm
  have hP'_pos : 0 < P' := by clear * - hP'_ge; omega
  have hDn : Covers3 n.divisors (2125761 * P) := by
    have hstep := covers3_mul_prime_pow (e := n.factorization pmax) (hS_prime pmax hpmax_mem)
      (Nat.mul_pos hu0_pos hP'_pos) hpmax_not_dvd hD_S' hpmax_bound
    have heq1 : u0 * P' * pmax ^ n.factorization pmax = n := by
      calc u0 * P' * pmax ^ n.factorization pmax
          = 3 ^ 12 * (5 ^ n.factorization 5 * (pmax ^ n.factorization pmax * P')) := by
            simp only [u0]; ring
        _ = 3 ^ 12 * (5 ^ n.factorization 5 * P) := by rw [← hP_eq]
        _ = n := hn_fac_prod.symm
    have heq2 : 2125761 * P' * pmax ^ n.factorization pmax = 2125761 * P := by
      rw [hP_eq]; ring
    rw [heq1, heq2] at hstep
    exact hstep
  -- Step 3: Bound `E = σ(n) - 2n` and take complement in `n.properDivisors`
  set u := 5 ^ n.factorization 5 * P
  have hcop_312_u : Nat.Coprime (3 ^ 12) u := by
    have h35 : Nat.Coprime 3 (5 ^ n.factorization 5) := (by norm_num : Nat.Coprime 3 5).pow_right _
    have h3P : Nat.Coprime 3 P := Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (h35.mul_right h3P).pow_left 12
  have hcop_311_u : Nat.Coprime (3 ^ 11) u := by
    have h35 : Nat.Coprime 3 (5 ^ n.factorization 5) := (by norm_num : Nat.Coprime 3 5).pow_right _
    have h3P : Nat.Coprime 3 P := Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (h35.mul_right h3P).pow_left 11
  have hn_u : n = 3 ^ 12 * u := hn_fac_prod
  have hm_u : m = 3 ^ 11 * u := hm_fac_prod
  have hsig_n_u : sigma 1 n = sigma 1 (3 ^ 12) * sigma 1 u := by
    rw [hn_u, isMultiplicative_sigma.map_mul_of_coprime hcop_312_u]
  have hsig_m_u : sigma 1 m = sigma 1 (3 ^ 11) * sigma 1 u := by
    rw [hm_u, isMultiplicative_sigma.map_mul_of_coprime hcop_311_u]
  have hsig_u_lt : sigma 1 u < 2 * u := by
    have h1 : sigma 1 (3 ^ 11) * sigma 1 u < 2 * (3 ^ 11 * u) := by
      rw [← hsig_m_u, ← hm_u]; exact hm_def
    have h311 : (3 ^ 11 : ℕ) = 177147 := by norm_num
    rw [sigma_3_pow_11, h311] at h1
    linarith
  set E := sigma 1 n - 2 * n
  have h2n_lt_sig : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  have hE_lt_sig_u : E < sigma 1 u := by
    have h3m_lt : 3 * sigma 1 m < 2 * n := by linarith [hm_def, hm_eq]
    rw [hsig_m_u, sigma_3_pow_11] at h3m_lt
    have hsn : sigma 1 n = 797161 * sigma 1 u := by rw [hsig_n_u, sigma_3_pow_12]
    exact Nat.sub_lt_left_of_lt_add (le_of_lt h2n_lt_sig) (by linarith)
  have hE_le_L : E ≤ 2125761 * P := by
    have h5a_le : 5 ^ n.factorization 5 ≤ 25 := by
      calc 5 ^ n.factorization 5 ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) h5_le2
        _ = 25 := by norm_num
    have hu_le : u ≤ 25 * P := Nat.mul_le_mul_right P h5a_le
    have h1 : E < 50 * P := by linarith [hE_lt_sig_u, hsig_u_lt, hu_le]
    have h2 : 50 * P ≤ 2125761 * P := Nat.mul_le_mul_right P (by norm_num)
    exact le_trans (le_of_lt h1) h2
  have hE_lt_n : E < n := by
    have hu_pos : 0 < u := by
      have hPpos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (hS_prime p hp).pos _)
      positivity
    have h1 : 2 * u < 3 ^ 12 * u := Nat.mul_lt_mul_of_pos_right (by norm_num) hu_pos
    rw [← hn_u] at h1
    exact lt_trans (lt_trans hE_lt_sig_u hsig_u_lt) h1
  have h3_dvd_E : 3 ∣ E := Nat.dvd_sub h3_sig_n (dvd_mul_of_dvd_right ⟨m, hm_eq⟩ 2)
  obtain ⟨T, hT_div, hT_sum⟩ := hDn E hE_le_L h3_dvd_E
  have hT_prop : T ⊆ n.properDivisors := by
    intro d hd
    have hmem := Nat.mem_divisors.mp (hT_div hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hmem.1, ?_⟩
    have hd_le_E : d ≤ E := by
      rw [← hT_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact lt_of_le_of_lt hd_le_E hE_lt_n
  have hprop_sum : (n.properDivisors).sum id = sigma 1 n - n := by
    have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by simp [sigma_apply]
    change ∑ i ∈ n.properDivisors, i = sigma 1 n - n
    exact Nat.eq_sub_of_add_eq (hsig ▸ hsum).symm
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit : (n.properDivisors \ T).sum id + T.sum id = (n.properDivisors).sum id :=
    Finset.sum_sdiff hT_prop
  rw [hT_sum, hprop_sum] at hsplit
  change (n.properDivisors \ T).sum id = n
  have h1 : n + E = sigma 1 n - n := by
    simp only [E]
    clear * - h2n_lt_sig
    omega
  exact Nat.add_right_cancel (hsplit.trans h1.symm)
