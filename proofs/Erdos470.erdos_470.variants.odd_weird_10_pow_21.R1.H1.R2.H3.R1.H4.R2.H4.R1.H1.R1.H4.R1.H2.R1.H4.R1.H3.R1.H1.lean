import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1`:
Every odd primitive abundant `n < 10^21` with `9` distinct prime factors, `3^10 ‖ n`, `5 ∣ n`, and `¬ 7 ∣ n`
is pseudoperfect.

Proof structure:
1. **Bounding `v_5(n) ≤ 3`**:
   If `4 ≤ v_5(n)`, then `625 ∣ n` and `σ(5^a)/5^a ≥ 31/25`. Deficiency of `m = n / 3` gives
   `∑_{p ∈ S} 1/p < 1/13`, so 7-prime AM-GM yields `10^21 < 3^10 * 625 * 91^7 < n < 10^21`.
2. **Branch 1 (`3 ∣ σ(n)`)**:
   Ternary induction on `baseSet 10 = {3^i, 5*3^i : i ≤ 10}` covers all multiples of `3` in `[0, 236193]`.
   Peeling `pmax = max(S)`, every `p ∈ S \ {pmax}` satisfies `3p - 3 ≤ 236193`, and lifting `S \ {pmax}`
   first covers `pmax` as well. Deficiency of `n / 3` bounds `E = σ(n) - 2n < 250 * P ≤ 236193 * P` and `E < n`,
   closing via complement in `n.properDivisors`.
3. **Branch 2 (`¬ 3 ∣ σ(n)`)**:
   Then `v_5(n) = 2` (`25 ‖ n`), `n` is not a square (since `3^10 * 25 * (11*13*15*17*19*21*23)^2 > 10^21`),
   so `2 ∣ σ(n)` and `E` is even.
   - **Branch 2A (`E ∉ {2, 22}`)**:
     Bitmask verification on `baseSet2 3` covers all even `E ∈ [4, 20]` and all integers in `[23, 540]`.
     Ternary induction extends `baseSet2 10` to `[23, 1180980]`, and ordered `CoversI` prime-power lifting
     (peeling `pmax = max(S)` last) covers `[23, 1180980 * P]`, closing every `E ≥ 23`.
   - **Branch 2B (`E ∈ {2, 22}`)**:
     Then `¬ 5 ∣ σ(n)` (since `5 ∣ n` and `E ≡ 2 mod 5`), `¬ 23 ∣ n` (from `23 ∣ σ(3^10)`), and `¬ 31 ∣ n`
     (from `31 ∣ σ(25)`). A 3910-node kernel-verified branch-and-bound DFS with O(1) leaf checks refutes
     all remaining cases in ~6s.
-/

open scoped BigOperators
open ArithmeticFunction

private lemma sigma_3_pow_9 : sigma 1 (3 ^ 9) = 29524 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_3_pow_10 : sigma 1 (3 ^ 10) = 88573 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_five : sigma 1 5 = 6 := by decide
private lemma sigma_five_sq : sigma 1 (5 ^ 2) = 31 := by decide
private lemma sigma_five_cube : sigma 1 (5 ^ 3) = 156 := by decide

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
    simp only [pow_succ]; ring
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

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul, add_comm]

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  induction e with
  | zero =>
    have h1 : sigma 1 (p ^ 0) = 1 := by simp
    have h2 : 2 ≤ p := hp.two_le
    rw [h1, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp e, pow_succ]
    have h2 : 2 ≤ p := hp.two_le
    have hmul : sigma 1 (p ^ e) * p * (p - 1) < p * p ^ e * p := by
      have : sigma 1 (p ^ e) * (p - 1) * p < p * p ^ e * p := Nat.mul_lt_mul_of_pos_right ih hp.pos
      linarith
    have heq : (sigma 1 (p ^ e) * p + 1) * (p - 1) = sigma 1 (p ^ e) * p * (p - 1) + (p - 1) := by ring
    have hstep : sigma 1 (p ^ e) * p * (p - 1) + p ≤ p * p ^ e * p := by
      have hdiv : p ∣ p * p ^ e * p := dvd_mul_left p _
      have hdiv2 : p ∣ sigma 1 (p ^ e) * p * (p - 1) := ⟨sigma 1 (p ^ e) * (p - 1), by ring⟩
      obtain ⟨a, ha⟩ := hdiv2
      obtain ⟨b, hb⟩ := hdiv
      have hab : a < b := by
        rw [ha, hb] at hmul
        exact Nat.lt_of_mul_lt_mul_left hmul
      rw [ha, hb]
      have : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
      linarith
    have hmul_eq : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

private lemma sigma_prime_pow_mul_pred_le_of_le {p q e : ℕ} (hq : q.Prime) (hpq : p ≤ q) (hp2 : 2 ≤ p) :
    sigma 1 (q ^ e) * (p - 1) < p * q ^ e := by
  have hlt := sigma_prime_pow_mul_pred_lt hq e
  have h1 : sigma 1 (q ^ e) * (q - 1) * p < q * q ^ e * p := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h2 : (p - 1) * q ≤ (q - 1) * p := by
    have : (p - 1) * q + q = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p); nlinarith
    have : (q - 1) * p + p = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
    omega
  have h3 : sigma 1 (q ^ e) * (p - 1) * q ≤ sigma 1 (q ^ e) * (q - 1) * p := by
    calc sigma 1 (q ^ e) * (p - 1) * q = sigma 1 (q ^ e) * ((p - 1) * q) := by ring
      _ ≤ sigma 1 (q ^ e) * ((q - 1) * p) := Nat.mul_le_mul_left _ h2
      _ = sigma 1 (q ^ e) * (q - 1) * p := by ring
  have h4 : sigma 1 (q ^ e) * (p - 1) * q < p * q ^ e * q := by linarith
  exact Nat.lt_of_mul_lt_mul_right h4

/- Step 1: 7-prime AM-GM ruling out `4 ≤ v_5(n)` -/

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

private lemma v5_le_three_of_v3_10 {n m : ℕ} {S : Finset ℕ}
    (hn : n < 10 ^ 21) (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime) (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (hn_fac_prod : n = 3 ^ 10 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hm_fac_prod : m = 3 ^ 9 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 9) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    n.factorization 5 ≤ 3 := by
  by_contra hgt
  have ha4 : 4 ≤ n.factorization 5 := by omega
  have hsig_div_eq :
      (sigma 1 m : ℝ) / (m : ℝ) =
        ((sigma 1 (3 ^ 9) : ℝ) / (3 ^ 9 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) *
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    rw [hsig_m, hm_fac_prod]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have h3_val : (sigma 1 (3 ^ 9) : ℝ) / (3 ^ 9 : ℝ) = (29524 : ℝ) / 19683 := by
    rw [sigma_3_pow_9]; norm_num
  have h5_lb : (31 : ℝ) / 25 ≤ (sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ) :=
    sigma_five_pow_ge_of_two_le (by omega)
  have hS_prod_lb :
      ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) ≤
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    exact sigma_prime_pow_div_ge (hS_prime p hp) (hS_epos p hp)
  have hprod_ge_sum := one_add_sum_le_prod_one_add S (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
  have hm_lt_two : (sigma 1 m : ℝ) / (m : ℝ) < 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [div_lt_iff₀ hm_pos]
    exact_mod_cast hm_def
  have hsum_lt : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < (7 : ℝ) / 91 := by
    have h1 : 0 ≤ (1 : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have h2 : ((29524 : ℝ) / 19683) * ((31 : ℝ) / 25) ≤
        ((sigma 1 (3 ^ 9) : ℝ) / (3 ^ 9 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) := by
      rw [h3_val]
      exact mul_le_mul_of_nonneg_left h5_lb (by positivity)
    have h3 : ((29524 : ℝ) / 19683) * ((31 : ℝ) / 25) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
        (sigma 1 m : ℝ) / (m : ℝ) := by
      rw [hsig_div_eq]
      exact mul_le_mul h2 (hprod_ge_sum.trans hS_prod_lb) h1 (by positivity)
    linarith
  have h91 : (91 : ℝ) ^ (7 : ℕ) < ∏ p ∈ S, (p : ℝ) :=
    amgm_prod_gt (by omega) (by norm_num) hS_card (fun p hp => (hS_prime p hp).pos) hsum_lt
  have hprod_le_pow : ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (hS_prime p hp).pos (hS_epos p hp)
  have h625_le : 625 ≤ 5 ^ n.factorization 5 := by
    calc (625 : ℕ) = 5 ^ 4 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) ha4
  have hn_lb_nat : 3 ^ 10 * (625 * ∏ p ∈ S, p) ≤ n := by
    rw [hn_fac_prod]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h625_le hprod_le_pow)
  have hn_lb_real : (3 ^ 10 * 625 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have h : ((3 ^ 10 * (625 * ∏ p ∈ S, p) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lb_nat
    push_cast at h
    linarith
  have h91_mul : (3 ^ 10 * 625 : ℝ) * (91 : ℝ) ^ (7 : ℕ) < (3 ^ 10 * 625 : ℝ) * ∏ p ∈ S, (p : ℝ) :=
    mul_lt_mul_of_pos_left h91 (by positivity)
  have hn_lt_real : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
  have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 10 * 625 : ℝ) * (91 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith

/- Branch 1: Ternary `baseSet` and `Covers3` lifting -/

private def baseSet (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (fun i => 3 ^ i) ∪
    (Finset.range (k + 1)).image (fun i => 5 * 3 ^ i)

private lemma baseSet_subset_divisors (k : ℕ) : baseSet k ⊆ (3 ^ k * 5).divisors := by
  intro x hx
  simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rw [Nat.mem_divisors]
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨(Nat.pow_dvd_pow 3 (by omega)).trans (dvd_mul_right (3 ^ k) 5), by positivity⟩
  · refine ⟨?_, by positivity⟩
    rw [mul_comm (3 ^ k) 5]
    exact Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 3 (by omega))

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
    rw [h15sum]; omega

private lemma baseSet_covers3_10 : Covers3 (baseSet 10) 236193 := by
  have h := baseSet_covers3 9
  have h2 : 4 * 3 ^ (9 + 1) - 3 = 236193 := by norm_num
  rw [h2] at h; exact h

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

/- Branch 2A: `baseSet2` interval coverage `[23, 20 * 3^k]` and `CoversI` lifting -/

private def baseSet2 (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (fun i => 3 ^ i) ∪
    ((Finset.range (k + 1)).image (fun i => 5 * 3 ^ i) ∪
      (Finset.range (k + 1)).image (fun i => 25 * 3 ^ i))

private lemma baseSet2_subset_divisors (k : ℕ) : baseSet2 k ⊆ (3 ^ k * 25).divisors := by
  intro x hx
  simp only [baseSet2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rw [Nat.mem_divisors]
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨(Nat.pow_dvd_pow 3 (by omega)).trans (dvd_mul_right (3 ^ k) 25), by positivity⟩
  · refine ⟨?_, by positivity⟩
    have h1 : 5 * 3 ^ i ∣ 25 * 3 ^ k := Nat.mul_dvd_mul (by norm_num) (Nat.pow_dvd_pow 3 (by omega))
    simpa [mul_comm] using h1
  · refine ⟨?_, by positivity⟩
    have h1 : 25 * 3 ^ i ∣ 25 * 3 ^ k := Nat.mul_dvd_mul_left 25 (Nat.pow_dvd_pow 3 (by omega))
    simpa [mul_comm] using h1

private lemma baseSet2_mono {a b : ℕ} (hab : a ≤ b) : baseSet2 a ⊆ baseSet2 b := by
  intro x hx
  simp only [baseSet2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx ⊢
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma baseSet2_succ_subset (k : ℕ) :
    ({1, 5} : Finset ℕ) ⊆ baseSet2 (k + 1) ∧
    (baseSet2 k).image (3 * ·) ⊆ baseSet2 (k + 1) := by
  constructor
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [baseSet2, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, by omega, by norm_num⟩
    · exact Or.inr (Or.inl ⟨0, by omega, by norm_num⟩)
  · intro x hx
    simp only [Finset.mem_image, baseSet2, Finset.mem_union, Finset.mem_range] at hx ⊢
    rcases hx with ⟨y, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
    · exact Or.inr (Or.inl ⟨i + 1, by omega, by rw [pow_succ]; ring⟩)
    · exact Or.inr (Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩)

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | x :: xs =>
    let m := subsetMask xs
    m ||| (m <<< x)

private lemma subsetMask_sound :
    ∀ (L : List ℕ), L.Nodup → ∀ z, (subsetMask L).testBit z = true →
      ∃ T ⊆ L.toFinset, T.sum id = z := by
  intro L
  induction L with
  | nil =>
    intro _ z hz
    simp only [subsetMask] at hz
    have hz0 : z = 0 := by
      cases z with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    exact ⟨∅, Finset.empty_subset _, by simp [hz0]⟩
  | cons x xs ih =>
    intro hnodup z hz
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at hz
    rcases hz with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := ih hxs_nd z h1
      refine ⟨T, hT.trans ?_, hsum⟩
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy))
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hxz, hbit⟩ := h2
      obtain ⟨T, hT, hsum⟩ := ih hxs_nd (z - x) hbit
      have hx_not_T : x ∉ T := fun hxT => hx_not (List.mem_toFinset.mp (hT hxT))
      refine ⟨insert x T, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyT
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hx_not_T, id_eq, hsum]
        omega

private def base2List3 : List ℕ := [225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1]

private lemma base2List3_nodup : base2List3.Nodup := by decide

private lemma base2List3_subset : base2List3.toFinset ⊆ baseSet2 3 := by
  decide +kernel

private lemma base2List3_mask_interval :
    (List.range 518).all (fun i => (subsetMask base2List3).testBit (23 + i)) = true := by
  decide +kernel

private lemma base2List3_mask_evens :
    ([4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ).all
      (fun z => (subsetMask base2List3).testBit z) = true := by
  decide +kernel

private def CoversI (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ z, 23 ≤ z → z ≤ L → ∃ T ⊆ D, T.sum id = z

private lemma baseSet2_coversI_3 : CoversI (baseSet2 3) 540 := by
  intro z hz1 hz2
  have hi : z - 23 ∈ List.range 518 := List.mem_range.mpr (by omega)
  have hbit := List.all_eq_true.mp base2List3_mask_interval (z - 23) hi
  have heq : 23 + (z - 23) = z := by omega
  rw [heq] at hbit
  obtain ⟨T, hT, hsum⟩ := subsetMask_sound base2List3 base2List3_nodup z hbit
  exact ⟨T, hT.trans base2List3_subset, hsum⟩

private lemma baseSet2_covers_evens {z : ℕ} (hz : z ∈ ([4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ)) :
    ∃ T ⊆ baseSet2 3, T.sum id = z := by
  have hbit := List.all_eq_true.mp base2List3_mask_evens z hz
  obtain ⟨T, hT, hsum⟩ := subsetMask_sound base2List3 base2List3_nodup z hbit
  exact ⟨T, hT.trans base2List3_subset, hsum⟩

private lemma baseSet2_coversI (k : ℕ) (hk : 3 ≤ k) :
    CoversI (baseSet2 k) (20 * 3 ^ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    simpa [show 20 * 3 ^ (3 + 0) = 540 by norm_num] using baseSet2_coversI_3
  | succ d ih =>
    intro z hz23 hzle
    by_cases hz73 : z ≤ 73
    · obtain ⟨T, hT, hsum⟩ := baseSet2_coversI_3 z hz23 (by omega)
      exact ⟨T, hT.trans (baseSet2_mono (by omega)), hsum⟩
    · have hk_eq : 3 + (d + 1) = (3 + d) + 1 := by omega
      rw [hk_eq] at hzle ⊢
      obtain ⟨h15_sub, h3_sub⟩ := baseSet2_succ_subset (3 + d)
      have h15_1 : ({1} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
      have h15_5 : ({5} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
      have h15_0 : (∅ : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := Finset.empty_subset _
      have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hq23 : 23 ≤ z / 3 := by omega
        have hqle : z / 3 ≤ 20 * 3 ^ (3 + d) := by rw [pow_succ] at hzle; omega
        obtain ⟨T, hT, hsum⟩ := ih (z / 3) hq23 hqle
        refine ⟨T.image (3 * ·), (Finset.image_subset_image hT).trans h3_sub, ?_⟩
        rw [sum_image_mul3, hsum]; omega
      · have hq23 : 23 ≤ (z - 1) / 3 := by omega
        have hqle : (z - 1) / 3 ≤ 20 * 3 ^ (3 + d) := by rw [pow_succ] at hzle; omega
        obtain ⟨T, hT, hsum⟩ := ih ((z - 1) / 3) hq23 hqle
        refine ⟨{1} ∪ T.image (3 * ·),
          Finset.union_subset (h15_1.trans h15_sub) ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
        rw [Finset.sum_union (disjoint_15_mul3 T {1} h15_1), sum_image_mul3, hsum]
        have h1sum : ({1} : Finset ℕ).sum id = 1 := by decide
        rw [h1sum]; omega
      · have hq23 : 23 ≤ (z - 5) / 3 := by omega
        have hqle : (z - 5) / 3 ≤ 20 * 3 ^ (3 + d) := by rw [pow_succ] at hzle; omega
        obtain ⟨T, hT, hsum⟩ := ih ((z - 5) / 3) hq23 hqle
        refine ⟨{5} ∪ T.image (3 * ·),
          Finset.union_subset (h15_5.trans h15_sub) ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
        rw [Finset.sum_union (disjoint_15_mul3 T {5} h15_5), sum_image_mul3, hsum]
        have h5sum : ({5} : Finset ℕ).sum id = 5 := by decide
        rw [h5sum]; omega

private lemma baseSet2_coversI_10 : CoversI (baseSet2 10) 1180980 := by
  have h := baseSet2_coversI 10 (by omega)
  have h2 : 20 * 3 ^ 10 = 1180980 := by norm_num
  rw [h2] at h; exact h

private lemma coversI_mul_prime_pow {u p e L : ℕ} (hp : p.Prime) (hu0 : 0 < u) (hpu : ¬ p ∣ u)
    (hD : CoversI u.divisors L) (hpL : 23 * p + 22 ≤ L) :
    CoversI (u * p ^ e).divisors (L * p ^ e) := by
  induction e with
  | zero => simpa using hD
  | succ e ih =>
    intro z hz23 hzle
    have hup_ne : u * p ^ (e + 1) ≠ 0 := mul_ne_zero (Nat.ne_of_gt hu0) (pow_ne_zero _ hp.ne_zero)
    by_cases hzL : z ≤ L
    · obtain ⟨T, hT, hsum⟩ := hD z hz23 hzL
      refine ⟨T, ?_, hsum⟩
      intro x hx
      obtain ⟨hd, _⟩ := Nat.mem_divisors.mp (hT hx)
      exact Nat.mem_divisors.mpr ⟨hd.trans (dvd_mul_right u _), hup_ne⟩
    · let q := (z - 23) / p
      let r := (z - 23) % p
      have hqr : p * q + r = z - 23 := Nat.div_add_mod (z - 23) p
      have hr_lt : r < p := Nat.mod_lt (z - 23) hp.pos
      have hq23 : 23 ≤ q := by
        have h1 : 23 * p ≤ z - 23 := by omega
        exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      have hqle : q ≤ L * p ^ e := by
        have h1 : p * q ≤ p * (L * p ^ e) := by
          calc p * q ≤ z - 23 := by omega
            _ ≤ z := Nat.sub_le z 23
            _ ≤ L * p ^ (e + 1) := hzle
            _ = p * (L * p ^ e) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left h1 hp.pos
      have hr_le : 23 + r ≤ L := by
        have : p ≥ 2 := hp.two_le
        omega
      obtain ⟨T1, hT1, hsum1⟩ := ih q hq23 hqle
      obtain ⟨T2, hT2, hsum2⟩ := hD (23 + r) (by omega) hr_le
      let T1' := T1.image (p * ·)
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
      have hsum1' : T1'.sum id = p * q := by
        have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
          Nat.eq_of_mul_eq_mul_left hp.pos h
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        change ∑ d ∈ T1, p * d = p * q
        rw [← Finset.mul_sum]
        change p * T1.sum id = p * q
        rw [hsum1]
      refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
      rw [Finset.sum_union hdisj, hsum1', hsum2]
      omega

private lemma coversI_mul_finset_prime_pow (S : Finset ℕ) (f : ℕ → ℕ) {u0 L0 : ℕ}
    (hu0 : 0 < u0) (hD0 : CoversI u0.divisors L0)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_cop : ∀ p ∈ S, ¬ p ∣ u0)
    (hS_bound : ∀ p ∈ S, 23 * p + 22 ≤ L0) :
    CoversI (u0 * ∏ p ∈ S, p ^ f p).divisors (L0 * ∏ p ∈ S, p ^ f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hD0
  | insert q T hqT ih =>
    have hqP : q.Prime := hS_prime q (Finset.mem_insert_self q T)
    have hTP : ∀ p ∈ T, p.Prime := fun p hp => hS_prime p (Finset.mem_insert_of_mem hp)
    have hTcop : ∀ p ∈ T, ¬ p ∣ u0 := fun p hp => hS_cop p (Finset.mem_insert_of_mem hp)
    have hTbound : ∀ p ∈ T, 23 * p + 22 ≤ L0 := fun p hp => hS_bound p (Finset.mem_insert_of_mem hp)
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
    have hq_le : 23 * q + 22 ≤ L0 * ∏ p ∈ T, p ^ f p := by
      calc 23 * q + 22 ≤ L0 := hS_bound q (Finset.mem_insert_self q T)
        _ = L0 * 1 := (mul_one L0).symm
        _ ≤ L0 * ∏ p ∈ T, p ^ f p := Nat.mul_le_mul_left L0 hprod_pos
    have hstep := coversI_mul_prime_pow (e := f q) hqP (Nat.mul_pos hu0 hprod_pos) hq_not_dvd ih' hq_le
    rw [Finset.prod_insert hqT]
    have heq1 : u0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = u0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    have heq2 : L0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = L0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    rw [heq1, heq2]
    exact hstep

/- Branch 2B: Kernel-verified 3910-node DFS refuting `¬ 3 ∣ σ(n)` and `E ∈ {2, 22}` -/

private def LIMIT10 : ℕ := 1000000000000000000000

private def primeList10 : List ℕ := [11, 13, 17, 19, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]

private def hasSmallDiv (n : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => false
  | d + 2 => (n % (d + 2) == 0 && Nat.blt (d + 2) n) || hasSmallDiv n (d + 1)

private lemma hasSmallDiv_sound {n : ℕ} :
    ∀ d, hasSmallDiv n d = true → ¬ n.Prime := by
  intro d
  induction d with
  | zero => simp [hasSmallDiv]
  | succ d ih =>
    cases d with
    | zero => simp [hasSmallDiv]
    | succ d =>
      simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq]
      rintro (⟨hmod, hlt⟩ | hrec)
      · intro hP
        have hdvd : d + 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hP.eq_one_or_self_of_dvd (d + 2) hdvd with h1 | h2 <;> omega
      · exact ih hrec

private def checkPrimesUpTo701 : Bool :=
  (List.range 701).all fun x =>
    Nat.blt x 11 || x == 23 || x == 31 || primeList10.contains x || hasSmallDiv x 27

private lemma checkPrimesUpTo701_ok : checkPrimesUpTo701 = true := by decide +kernel

private lemma primeList10_pairwise : primeList10.Pairwise (· < ·) := by decide +kernel

private lemma primeList10_gt7 : ∀ q ∈ primeList10, 7 < q := by decide +kernel

private lemma primeList10_lt701 : ∀ q ∈ primeList10, q < 701 := by decide +kernel

private def PrimeSuffix (p_prev : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧
  (∀ q ∈ ps, p_prev < q ∧ q < 701) ∧
  (∀ q < 701, p_prev < q → q.Prime → q ≠ 23 → q ≠ 31 → q ∈ ps)

private lemma primeList10_suffix : PrimeSuffix 7 primeList10 := by
  refine ⟨primeList10_pairwise, fun q hq => ⟨primeList10_gt7 q hq, primeList10_lt701 q hq⟩, ?_⟩
  intro q hq701 hq7 hqP hq23 hq31
  have hmem : q ∈ List.range 701 := List.mem_range.mpr hq701
  have hcheck := List.all_eq_true.mp checkPrimesUpTo701_ok q hmem
  simp only [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at hcheck
  have hq11 : 11 ≤ q := by
    have h8 : q ≠ 8 := fun h => (by norm_num : ¬ Nat.Prime 8) (h ▸ hqP)
    have h9 : q ≠ 9 := fun h => (by norm_num : ¬ Nat.Prime 9) (h ▸ hqP)
    have h10 : q ≠ 10 := fun h => (by norm_num : ¬ Nat.Prime 10) (h ▸ hqP)
    omega
  rcases hcheck with (((h1 | h2) | h3) | h4) | h5
  · omega
  · exact absurd h2 hq23
  · exact absurd h3 hq31
  · exact h4
  · exact absurd hqP (hasSmallDiv_sound 27 h5)

private def checkLeaf10 (m sm p_prev : ℕ) : Bool :=
  let D := 2 * m - sm
  let e1ok (E : ℕ) : Bool :=
    if Nat.blt E sm && (sm - E) % D == 0 then
      let p7 := (sm - E) / D
      Nat.ble p7 p_prev || Nat.ble LIMIT10 (m * p7)
    else true
  let e2ok : Bool :=
    Nat.ble LIMIT10 (m * (p_prev + 1) * (p_prev + 1)) || Nat.ble (sm * (p_prev + 1)) (2 * m * p_prev)
  e1ok 2 && e1ok 22 && e2ok

private def checkPowers10 (fuel : ℕ) (p pe sp rem1 m sm : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if Nat.ble LIMIT10 (m * pe * (p + 1) ^ rem1) then true
    else
      let ok1 :=
        if sp % 3 != 0 && sp % 5 != 0 && Nat.blt (sm * sp) (2 * (m * pe)) then
          next (m * pe) (sm * sp) p
        else true
      ok1 && checkPowers10 fuel p (pe * p) (sp * p + 1) rem1 m sm next

private def checkList10 (rem2 m sm : ℕ) (step : ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let p := 701
    Nat.ble (sm * p ^ rem2) (2 * m * (p - 1) ^ rem2) || Nat.ble LIMIT10 (m * p ^ rem2)
  | p :: tail =>
    if Nat.ble (sm * p ^ rem2) (2 * m * (p - 1) ^ rem2) || Nat.ble LIMIT10 (m * p ^ rem2) then true
    else
      checkPowers10 10 p p (p + 1) (rem2 - 1) m sm (fun nm nsm np => step nm nsm np tail)
      && checkList10 rem2 m sm step tail

private def checkDFS10 : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, m, sm, p_prev, _ => checkLeaf10 m sm p_prev
  | rem + 2, m, sm, _, ps =>
    checkList10 (rem + 2) m sm (fun nm nsm np ntail => checkDFS10 (rem + 1) nm nsm np ntail) ps

private lemma checkDFS10_ok : checkDFS10 7 1476225 2745763 7 primeList10 = true := by
  decide +kernel

private lemma tail_prune_contra {m sm p_lb : ℕ} {qs : List ℕ} {es : ℕ → ℕ}
    (hp2 : 2 ≤ p_lb) (_hm0 : 0 < m)
    (hqs_P : ∀ q ∈ qs, q.Prime) (hqs_ge : ∀ q ∈ qs, p_lb ≤ q)
    (hqs_e : ∀ q ∈ qs, 1 ≤ es q)
    (hsize : m * (qs.map (fun q => q ^ es q)).prod < LIMIT10)
    (hab : 2 * (m * (qs.map (fun q => q ^ es q)).prod) <
      sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod)
    (hprune : sm * p_lb ^ qs.length ≤ 2 * m * (p_lb - 1) ^ qs.length ∨
      LIMIT10 ≤ m * p_lb ^ qs.length) :
    False := by
  rcases hprune with hab_p | hsize_p
  · have hprod_ineq :
        ∀ (L : List ℕ), (∀ q ∈ L, q.Prime) → (∀ q ∈ L, p_lb ≤ q) →
          (L.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ L.length ≤
            p_lb ^ L.length * (L.map (fun q => q ^ es q)).prod := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons q L ih =>
        intro hLP hLge
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        have hqP := hLP q (List.mem_cons_self ..)
        have hqge := hLge q (List.mem_cons_self ..)
        have h1 : sigma 1 (q ^ es q) * (p_lb - 1) ≤ p_lb * q ^ es q :=
          le_of_lt (sigma_prime_pow_mul_pred_le_of_le hqP hqge hp2)
        have h2 := ih (fun x hx => hLP x (List.mem_cons_of_mem q hx))
          (fun x hx => hLge x (List.mem_cons_of_mem q hx))
        calc sigma 1 (q ^ es q) * (L.map (fun q => sigma 1 (q ^ es q))).prod *
              ((p_lb - 1) ^ L.length * (p_lb - 1))
            = (sigma 1 (q ^ es q) * (p_lb - 1)) *
              ((L.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ L.length) := by ring
          _ ≤ (p_lb * q ^ es q) * (p_lb ^ L.length * (L.map (fun q => q ^ es q)).prod) :=
              Nat.mul_le_mul h1 h2
          _ = p_lb ^ L.length * p_lb * (q ^ es q * (L.map (fun q => q ^ es q)).prod) := by ring
    have hpi := hprod_ineq qs hqs_P hqs_ge
    have hpm1_pos : 0 < (p_lb - 1) ^ qs.length := pow_pos (by omega) _
    have hlt1 : 2 * (m * (qs.map (fun q => q ^ es q)).prod) * (p_lb - 1) ^ qs.length <
        sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ qs.length :=
      Nat.mul_lt_mul_of_pos_right hab hpm1_pos
    have hle1 : sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ qs.length ≤
        sm * p_lb ^ qs.length * (qs.map (fun q => q ^ es q)).prod := by
      calc sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ qs.length
          = sm * ((qs.map (fun q => sigma 1 (q ^ es q))).prod * (p_lb - 1) ^ qs.length) := by ring
        _ ≤ sm * (p_lb ^ qs.length * (qs.map (fun q => q ^ es q)).prod) := Nat.mul_le_mul_left sm hpi
        _ = sm * p_lb ^ qs.length * (qs.map (fun q => q ^ es q)).prod := by ring
    have hle2 : sm * p_lb ^ qs.length * (qs.map (fun q => q ^ es q)).prod ≤
        2 * m * (p_lb - 1) ^ qs.length * (qs.map (fun q => q ^ es q)).prod :=
      Nat.mul_le_mul_right _ hab_p
    have heq : 2 * m * (p_lb - 1) ^ qs.length * (qs.map (fun q => q ^ es q)).prod =
        2 * (m * (qs.map (fun q => q ^ es q)).prod) * (p_lb - 1) ^ qs.length := by ring
    omega
  · have hprod_ge : ∀ (L : List ℕ), (∀ q ∈ L, p_lb ≤ q) → (∀ q ∈ L, 1 ≤ es q) →
        p_lb ^ L.length ≤ (L.map (fun q => q ^ es q)).prod := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons q L ih =>
        intro hLge hLe
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        have hqge := hLge q (List.mem_cons_self ..)
        have hqe := hLe q (List.mem_cons_self ..)
        have h1 : p_lb ≤ q ^ es q :=
          calc p_lb ≤ q := hqge
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ es q := Nat.pow_le_pow_right (by omega) hqe
        have h2 := ih (fun x hx => hLge x (List.mem_cons_of_mem q hx))
          (fun x hx => hLe x (List.mem_cons_of_mem q hx))
        calc p_lb ^ L.length * p_lb = p_lb * p_lb ^ L.length := by ring
          _ ≤ q ^ es q * (L.map (fun q => q ^ es q)).prod := Nat.mul_le_mul h1 h2
    have hpg := hprod_ge qs hqs_ge hqs_e
    have : LIMIT10 ≤ m * (qs.map (fun q => q ^ es q)).prod :=
      hsize_p.trans (Nat.mul_le_mul_left m hpg)
    omega

private lemma checkLeaf10_sound {m sm p_prev p7 e7 : ℕ}
    (_hm0 : 0 < m) (hdef : sm < 2 * m) (hp_prev : 1 ≤ p_prev)
    (hp7_P : p7.Prime) (hp7_gt : p_prev < p7) (he7 : 1 ≤ e7)
    (hsize : m * p7 ^ e7 < LIMIT10)
    (hab : 2 * (m * p7 ^ e7) < sm * sigma 1 (p7 ^ e7))
    (hE : sm * sigma 1 (p7 ^ e7) - 2 * (m * p7 ^ e7) = 2 ∨
      sm * sigma 1 (p7 ^ e7) - 2 * (m * p7 ^ e7) = 22)
    (hchk : checkLeaf10 m sm p_prev = true) :
    False := by
  simp only [checkLeaf10, Bool.and_eq_true] at hchk
  obtain ⟨⟨he1_2, he1_22⟩, he2⟩ := hchk
  by_cases he1 : e7 = 1
  · subst he1
    have hsig : sigma 1 (p7 ^ 1) = p7 + 1 := by
      rw [sigma_one_apply_prime_pow hp7_P]; simp [Finset.sum_range_succ, add_comm]
    rw [hsig] at hab hE
    rw [pow_one] at hsize hab hE
    have check_E : ∀ E, sm * (p7 + 1) - 2 * (m * p7) = E →
        (if Nat.blt E sm = true ∧ ((sm - E) % (2 * m - sm) == 0) = true then
          Nat.ble ((sm - E) / (2 * m - sm)) p_prev || Nat.ble LIMIT10 (m * ((sm - E) / (2 * m - sm)))
        else true) = true → False := by
      intro E hEq hcond
      set D := 2 * m - sm
      have hDpos : 0 < D := by omega
      have hsm_E : sm - E = D * p7 := by
        have h1 : sm * p7 + sm = 2 * m * p7 + E := by
          have : sm * (p7 + 1) = sm * p7 + sm := by ring
          have : 2 * (m * p7) = 2 * m * p7 := by ring
          omega
        have h2 : D * p7 + sm * p7 = 2 * m * p7 := by
          have := Nat.sub_add_cancel (le_of_lt hdef)
          calc D * p7 + sm * p7 = (D + sm) * p7 := by ring
            _ = 2 * m * p7 := by rw [this]
        omega
      have hE_lt : E < sm := by
        have : 0 < D * p7 := Nat.mul_pos hDpos hp7_P.pos
        omega
      have hmod0 : (sm - E) % D = 0 := by rw [hsm_E, Nat.mul_mod_right]
      have hdiv : (sm - E) / D = p7 := by rw [hsm_E, Nat.mul_div_cancel_left p7 hDpos]
      have hcond' : Nat.blt E sm = true ∧ ((sm - E) % D == 0) = true := by
        simp only [Nat.blt_eq, beq_iff_eq]
        exact ⟨hE_lt, hmod0⟩
      rw [if_pos hcond'] at hcond
      simp only [Bool.or_eq_true, Nat.ble_eq, hdiv] at hcond
      rcases hcond with h1 | h2 <;> omega
    rcases hE with h2 | h22
    · exact check_E 2 h2 he1_2
    · exact check_E 22 h22 he1_22
  · have he2_ge : 2 ≤ e7 := by omega
    simp only [Bool.or_eq_true, Nat.ble_eq] at he2
    rcases he2 with hsz | hab_p
    · have h1 : (p_prev + 1) * (p_prev + 1) ≤ p7 ^ e7 := by
        calc (p_prev + 1) * (p_prev + 1) = (p_prev + 1) ^ 2 := by ring
          _ ≤ p7 ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_P.pos he2_ge
      have h2 : m * (p_prev + 1) * (p_prev + 1) ≤ m * p7 ^ e7 := by
        have := Nat.mul_le_mul_left m h1; linarith
      omega
    · have h1 : sigma 1 (p7 ^ e7) * p_prev < (p_prev + 1) * p7 ^ e7 := by
        have := sigma_prime_pow_mul_pred_le_of_le (p := p_prev + 1) (e := e7) hp7_P (by omega) (by omega)
        simpa using this
      have h2 : 2 * (m * p7 ^ e7) * p_prev < sm * sigma 1 (p7 ^ e7) * p_prev :=
        Nat.mul_lt_mul_of_pos_right hab hp_prev
      have h3 : sm * sigma 1 (p7 ^ e7) * p_prev ≤ sm * ((p_prev + 1) * p7 ^ e7) := by
        calc sm * sigma 1 (p7 ^ e7) * p_prev = sm * (sigma 1 (p7 ^ e7) * p_prev) := by ring
          _ ≤ sm * ((p_prev + 1) * p7 ^ e7) := Nat.mul_le_mul_left sm (le_of_lt h1)
      have h4 : sm * (p_prev + 1) * p7 ^ e7 ≤ 2 * m * p_prev * p7 ^ e7 :=
        Nat.mul_le_mul_right _ hab_p
      have heq1 : 2 * (m * p7 ^ e7) * p_prev = 2 * m * p_prev * p7 ^ e7 := by ring
      have heq2 : sm * ((p_prev + 1) * p7 ^ e7) = sm * (p_prev + 1) * p7 ^ e7 := by ring
      omega

private lemma checkPowers10_sound :
    ∀ (fuel p e rem1 m sm E_p : ℕ) (next : ℕ → ℕ → ℕ → Bool),
      p.Prime → 1 ≤ e → e ≤ E_p →
      checkPowers10 fuel p (p ^ e) (sigma 1 (p ^ e)) rem1 m sm next = true →
      m * p ^ E_p * (p + 1) ^ rem1 < LIMIT10 →
      ¬ 3 ∣ sigma 1 (p ^ E_p) →
      ¬ 5 ∣ sigma 1 (p ^ E_p) →
      sm * sigma 1 (p ^ E_p) < 2 * (m * p ^ E_p) →
      next (m * p ^ E_p) (sm * sigma 1 (p ^ E_p)) p = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ hchk
    simp [checkPowers10] at hchk
  | succ fuel ih =>
    intro p e rem1 m sm E_p next hp he heE hchk hsz h3 h5 hdef
    simp only [checkPowers10] at hchk
    have hnot_lim : ¬ (Nat.ble LIMIT10 (m * p ^ e * (p + 1) ^ rem1) = true) := by
      rw [Nat.ble_eq]
      have hpe_le : p ^ e ≤ p ^ E_p := Nat.pow_le_pow_right hp.pos heE
      have h1 : m * p ^ e * (p + 1) ^ rem1 ≤ m * p ^ E_p * (p + 1) ^ rem1 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hpe_le)
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    obtain ⟨hok1, hrec⟩ := hchk
    by_cases heq : e = E_p
    · subst heq
      have hcond : (sigma 1 (p ^ e) % 3 != 0 && sigma 1 (p ^ e) % 5 != 0 &&
          Nat.blt (sm * sigma 1 (p ^ e)) (2 * (m * p ^ e))) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq]
        refine ⟨⟨?_, ?_⟩, hdef⟩
        · exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
        · exact fun h => h5 (Nat.dvd_of_mod_eq_zero h)
      rw [if_pos hcond] at hok1
      exact hok1
    · have hrec' : checkPowers10 fuel p (p ^ (e + 1)) (sigma 1 (p ^ (e + 1))) rem1 m sm next = true := by
        rw [sigma_prime_pow_succ hp e, pow_succ]
        exact hrec
      exact ih p (e + 1) rem1 m sm E_p next hp (by omega) (by omega) hrec' hsz h3 h5 hdef

private lemma checkDFS10_sound :
    ∀ (rem : ℕ) (m sm p_prev : ℕ) (ps : List ℕ) (qs : List ℕ) (es : ℕ → ℕ),
      1 ≤ rem → qs.length = rem → 0 < m → sm < 2 * m → 7 ≤ p_prev →
      PrimeSuffix p_prev ps →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ p_prev < q ∧ q ≠ 23 ∧ q ≠ 31 ∧ 1 ≤ es q) →
      (∀ q ∈ qs, ¬ 3 ∣ sigma 1 (q ^ es q) ∧ ¬ 5 ∣ sigma 1 (q ^ es q)) →
      (∀ (k : ℕ), 1 ≤ k → k < qs.length →
        sm * ((qs.take k).map (fun q => sigma 1 (q ^ es q))).prod <
          2 * (m * ((qs.take k).map (fun q => q ^ es q)).prod)) →
      m * (qs.map (fun q => q ^ es q)).prod < LIMIT10 →
      2 * (m * (qs.map (fun q => q ^ es q)).prod) <
        sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod →
      (sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod -
        2 * (m * (qs.map (fun q => q ^ es q)).prod) = 2 ∨
       sm * (qs.map (fun q => sigma 1 (q ^ es q))).prod -
        2 * (m * (qs.map (fun q => q ^ es q)).prod) = 22) →
      checkDFS10 rem m sm p_prev ps = true →
      False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    cases rem with
    | zero =>
      intro m sm p_prev ps qs es _ hlen hm0 hdef hp7 _ _ hqs_prop _ _ hsize hab hE hchk
      match qs with
      | [p7] =>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsize hab hE
        obtain ⟨hp7P, hp7gt, _, _, he7⟩ := hqs_prop p7 (List.mem_cons_self ..)
        exact checkLeaf10_sound hm0 hdef (by omega) hp7P hp7gt he7 hsize hab hE hchk
      | [] => simp at hlen
      | _ :: _ :: _ => simp at hlen
    | succ rem =>
      intro m sm p_prev ps qs es _ hlen hm0 hdef hp7 hsuf hpw hqs_prop hqs_35 htake hsize hab hE hchk
      simp only [checkDFS10] at hchk
      have hlist : ∀ (ps : List ℕ) (p_prev : ℕ), 7 ≤ p_prev → PrimeSuffix p_prev ps →
          (∀ q ∈ qs, p_prev < q) →
          checkList10 (rem + 2) m sm (fun nm nsm np ntail => checkDFS10 (rem + 1) nm nsm np ntail) ps = true →
          False := by
        intro ps
        induction ps with
        | nil =>
          intro p_prev _ hsuf' hgt hchk'
          simp only [checkList10, Bool.or_eq_true, Nat.ble_eq] at hchk'
          have hge701 : ∀ q ∈ qs, 701 ≤ q := fun q hq => by
            by_contra hlt
            obtain ⟨hqP, _, hq23, hq31, _⟩ := hqs_prop q hq
            have hmem := hsuf'.2.2 q (by omega) (hgt q hq) hqP hq23 hq31
            simp at hmem
          rw [← hlen] at hchk'
          exact tail_prune_contra (by norm_num) hm0 (fun q hq => (hqs_prop q hq).1) hge701
            (fun q hq => (hqs_prop q hq).2.2.2.2) hsize hab hchk'
        | cons p tail ih_ps =>
          intro p_prev hp7' hsuf' hgt hchk'
          simp only [checkList10] at hchk'
          have ⟨hp_gt_prev, hp_lt701⟩ := hsuf'.2.1 p (List.mem_cons_self ..)
          have hp2 : 2 ≤ p := by omega
          have htail_suf : PrimeSuffix p tail := by
            obtain ⟨hpw_ps, hbounds, hcomp⟩ := hsuf'
            obtain ⟨hp_lt_tail, htail_pw⟩ := List.pairwise_cons.mp hpw_ps
            refine ⟨htail_pw, fun q hq => ⟨hp_lt_tail q hq, (hbounds q (List.mem_cons_of_mem p hq)).2⟩, ?_⟩
            intro q hq701 hqp hqP hq23 hq31
            have hmem := hcomp q hq701 (lt_trans hp_gt_prev hqp) hqP hq23 hq31
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · omega
            · exact hmem'
          have hge_p : ∀ q ∈ qs, p ≤ q := fun q hq => by
            by_contra hlt
            obtain ⟨hqP, _, hq23, hq31, _⟩ := hqs_prop q hq
            have hq701 : q < 701 := by omega
            have hmem := hsuf'.2.2 q hq701 (hgt q hq) hqP hq23 hq31
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · omega
            · have := (List.pairwise_cons.mp hsuf'.1).1 q hmem'; omega
          by_cases hpr : (Nat.ble (sm * p ^ (rem + 2)) (2 * m * (p - 1) ^ (rem + 2)) ||
              Nat.ble LIMIT10 (m * p ^ (rem + 2))) = true
          · simp only [Bool.or_eq_true, Nat.ble_eq] at hpr
            rw [← hlen] at hpr
            exact tail_prune_contra hp2 hm0 (fun q hq => (hqs_prop q hq).1) hge_p
              (fun q hq => (hqs_prop q hq).2.2.2.2) hsize hab hpr
          · rw [if_neg hpr, Bool.and_eq_true] at hchk'
            obtain ⟨hpow_ok, htail_ok⟩ := hchk'
            cases qs with
            | nil => simp at hlen
            | cons q1 qt =>
              have hq1_ge : p ≤ q1 := hge_p q1 (List.mem_cons_self ..)
              by_cases hq1_eq : q1 = p
              · subst hq1_eq
                have hqt_len : qt.length = rem + 1 := by simp at hlen; omega
                have hq1_mem : q1 ∈ q1 :: qt := List.mem_cons_self ..
                obtain ⟨hq1P, _, _, _, hq1e⟩ := hqs_prop q1 hq1_mem
                obtain ⟨hq1_3, hq1_5⟩ := hqs_35 q1 hq1_mem
                obtain ⟨hq1_lt_qt, hqt_pw⟩ := List.pairwise_cons.mp hpw
                have hdef1 : sm * sigma 1 (q1 ^ es q1) < 2 * (m * q1 ^ es q1) := by
                  have ht := htake 1 (by omega) (by omega)
                  simpa using ht
                have hsz1 : m * q1 ^ es q1 * (q1 + 1) ^ (rem + 1) < LIMIT10 := by
                  have hprod_qt : (q1 + 1) ^ qt.length ≤ (qt.map (fun q => q ^ es q)).prod := by
                    have hgen : ∀ (L : List ℕ), (∀ q ∈ L, q1 + 1 ≤ q) → (∀ q ∈ L, 1 ≤ es q) →
                        (q1 + 1) ^ L.length ≤ (L.map (fun q => q ^ es q)).prod := by
                      intro L
                      induction L with
                      | nil => intro _ _; simp
                      | cons x xs ihl =>
                        intro h1 h2
                        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
                        have hx1 := h1 x (List.mem_cons_self ..)
                        have hx2 := h2 x (List.mem_cons_self ..)
                        have hxp : q1 + 1 ≤ x ^ es x :=
                          calc q1 + 1 ≤ x := hx1
                            _ = x ^ 1 := (pow_one x).symm
                            _ ≤ x ^ es x := Nat.pow_le_pow_right (by omega) hx2
                        have hrec := ihl (fun y hy => h1 y (List.mem_cons_of_mem x hy))
                          (fun y hy => h2 y (List.mem_cons_of_mem x hy))
                        calc (q1 + 1) ^ xs.length * (q1 + 1) = (q1 + 1) * (q1 + 1) ^ xs.length := by ring
                          _ ≤ x ^ es x * (xs.map (fun q => q ^ es q)).prod := Nat.mul_le_mul hxp hrec
                    exact hgen qt (fun x hx => by have := hq1_lt_qt x hx; omega)
                      (fun x hx => (hqs_prop x (List.mem_cons_of_mem q1 hx)).2.2.2.2)
                  rw [hqt_len] at hprod_qt
                  simp only [List.map_cons, List.prod_cons] at hsize
                  have hle : m * q1 ^ es q1 * (q1 + 1) ^ (rem + 1) ≤
                      m * (q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod) := by
                    have := Nat.mul_le_mul_left (m * q1 ^ es q1) hprod_qt
                    linarith
                  omega
                have hnext_ok : checkDFS10 (rem + 1) (m * q1 ^ es q1) (sm * sigma 1 (q1 ^ es q1)) q1 tail = true := by
                  have hpow1 : checkPowers10 10 q1 (q1 ^ 1) (sigma 1 (q1 ^ 1)) (rem + 1) m sm
                      (fun nm nsm np => checkDFS10 (rem + 1) nm nsm np tail) = true := by
                    have hsig1 : sigma 1 (q1 ^ 1) = q1 + 1 := by
                      rw [sigma_one_apply_prime_pow hq1P]; simp [Finset.sum_range_succ, add_comm]
                    rw [hsig1, pow_one]
                    simpa using hpow_ok
                  exact checkPowers10_sound 10 q1 1 (rem + 1) m sm (es q1)
                    (fun nm nsm np => checkDFS10 (rem + 1) nm nsm np tail)
                    hq1P (by omega) hq1e hpow1 hsz1 hq1_3 hq1_5 hdef1
                have hqt_prop : ∀ q ∈ qt, q.Prime ∧ q1 < q ∧ q ≠ 23 ∧ q ≠ 31 ∧ 1 ≤ es q := fun q hq => by
                  obtain ⟨h1, _, h3, h4, h5⟩ := hqs_prop q (List.mem_cons_of_mem q1 hq)
                  exact ⟨h1, hq1_lt_qt q hq, h3, h4, h5⟩
                have hqt_35 : ∀ q ∈ qt, ¬ 3 ∣ sigma 1 (q ^ es q) ∧ ¬ 5 ∣ sigma 1 (q ^ es q) := fun q hq =>
                  hqs_35 q (List.mem_cons_of_mem q1 hq)
                have hqt_take : ∀ k, 1 ≤ k → k < qt.length →
                    sm * sigma 1 (q1 ^ es q1) * ((qt.take k).map (fun q => sigma 1 (q ^ es q))).prod <
                      2 * (m * q1 ^ es q1 * ((qt.take k).map (fun q => q ^ es q)).prod) := by
                  intro k hk1 hklen
                  have ht := htake (k + 1) (by omega) (by simp; omega)
                  simp only [List.take_succ_cons, List.map_cons, List.prod_cons] at ht
                  linarith
                simp only [List.map_cons, List.prod_cons] at hsize hab hE
                have hsz' : m * q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod < LIMIT10 := by linarith
                have hab' : 2 * (m * q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod) <
                    sm * sigma 1 (q1 ^ es q1) * (qt.map (fun q => sigma 1 (q ^ es q))).prod := by linarith
                have hE' :
                    sm * sigma 1 (q1 ^ es q1) * (qt.map (fun q => sigma 1 (q ^ es q))).prod -
                      2 * (m * q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod) = 2 ∨
                    sm * sigma 1 (q1 ^ es q1) * (qt.map (fun q => sigma 1 (q ^ es q))).prod -
                      2 * (m * q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod) = 22 := by
                  have hmul1 : sm * sigma 1 (q1 ^ es q1) * (qt.map (fun q => sigma 1 (q ^ es q))).prod =
                      sm * (sigma 1 (q1 ^ es q1) * (qt.map (fun q => sigma 1 (q ^ es q))).prod) := by ring
                  have hmul2 : m * q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod =
                      m * (q1 ^ es q1 * (qt.map (fun q => q ^ es q)).prod) := by ring
                  rw [hmul1, hmul2]; exact hE
                exact ih (m * q1 ^ es q1) (sm * sigma 1 (q1 ^ es q1)) q1 tail qt es
                  (by omega) hqt_len (Nat.mul_pos hm0 (pow_pos hq1P.pos _)) hdef1 (by omega)
                  htail_suf hqt_pw hqt_prop hqt_35 hqt_take hsz' hab' hE' hnext_ok
              · have hgt_p : ∀ q ∈ q1 :: qt, p < q := fun q hq => by
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hqt
                  · omega
                  · have := (List.pairwise_cons.mp hpw).1 q hqt; omega
                exact ih_ps p (by omega) htail_suf hgt_p htail_ok
      exact hlist ps p_prev hp7 hsuf (fun q hq => (hqs_prop q hq).2.1) hchk

/- Odd-product lower bounds -/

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

private lemma prod_seven_odd : ∏ i ∈ Finset.range 7, (11 + 2 * i) = 334639305 := by
  norm_num [Finset.prod_range_succ]

/- Main theorem -/

private lemma pseudoperfect_of_proper_subset_sum_E {n : ℕ} (hn0 : n ≠ 0) (hab : n.Abundant)
    (T : Finset ℕ) (hT_div : T ⊆ n.divisors) (hT_sum : T.sum id = sigma 1 n - 2 * n)
    (hE_lt_n : sigma 1 n - 2 * n < n) :
    n.Pseudoperfect := by
  have hT_prop : T ⊆ n.properDivisors := by
    intro d hd
    have hmem := Nat.mem_divisors.mp (hT_div hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hmem.1, ?_⟩
    have hd_le_E : d ≤ sigma 1 n - 2 * n := by
      rw [← hT_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact lt_of_le_of_lt hd_le_E hE_lt_n
  have h2n_lt_sig : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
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
  have h1 : n + (sigma 1 n - 2 * n) = sigma 1 n - n := by
    clear * - h2n_lt_sig
    omega
  exact Nat.add_right_cancel (hsplit.trans h1.symm)

private lemma branch2B_contra {n : ℕ} {S : Finset ℕ}
    (hn : n < 10 ^ 21) (_hn0 : n ≠ 0) (h2n_lt_sig : 2 * n < sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (h5 : 5 ∣ n)
    (hS_card : S.card = 7) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge11 : ∀ p ∈ S, 11 ≤ p) (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (hS_dvd : ∀ p ∈ S, p ∣ n)
    (hS_cop_u0 : ∀ p ∈ S, ¬ p ∣ (3 ^ 10 * 5 ^ n.factorization 5))
    (ha2 : n.factorization 5 = 2)
    (hn_fac_prod : n = 3 ^ 10 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_n : sigma 1 n =
      sigma 1 (3 ^ 10) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)))
    (h3_sig_n : ¬ 3 ∣ sigma 1 n)
    (hE222 : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 22) :
    False := by
  set P := ∏ p ∈ S, p ^ n.factorization p
  set u0 := 3 ^ 10 * 5 ^ n.factorization 5
  have hnot5_sig : ¬ 5 ∣ sigma 1 n := by
    intro h5s
    have h5E : 5 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h5s (h5.mul_left 2)
    rcases hE222 with h | h <;> (rw [h] at h5E; norm_num at h5E)
  have hnot23 : ¬ 23 ∣ n := by
    intro h23n
    have h23s : 23 ∣ sigma 1 n := by
      rw [hsig_n, sigma_3_pow_10]
      exact ((by norm_num : 23 ∣ 88573)).mul_right _
    have h23E : 23 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h23s (h23n.mul_left 2)
    rcases hE222 with h | h <;> (rw [h] at h23E; norm_num at h23E)
  have hnot31 : ¬ 31 ∣ n := by
    intro h31n
    have h31s : 31 ∣ sigma 1 n := by
      rw [hsig_n, ha2, sigma_five_sq]
      exact (dvd_mul_right 31 _).mul_left _
    have h31E : 31 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h31s (h31n.mul_left 2)
    rcases hE222 with h | h <;> (rw [h] at h31E; norm_num at h31E)
  set qs := S.sort (· ≤ ·)
  have hqs_mem : ∀ q, q ∈ qs ↔ q ∈ S := fun q => Finset.mem_sort (· ≤ ·)
  have hqs_len : qs.length = 7 := by rw [Finset.length_sort, hS_card]
  have hqs_nd : qs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hqs_pw_le : qs.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hqs_pw : qs.Pairwise (· < ·) := by
    have := List.pairwise_and_iff.mpr ⟨hqs_pw_le, hqs_nd⟩
    exact this.imp fun h => lt_of_le_of_ne h.1 h.2
  have hqs_toFinset : qs.toFinset = S := by
    ext q; rw [List.mem_toFinset, hqs_mem]
  have hprod_qs : (qs.map (fun q => q ^ n.factorization q)).prod = P := by
    have := List.prod_toFinset (fun q => q ^ n.factorization q) hqs_nd
    rw [hqs_toFinset] at this
    exact this.symm
  have hsig_qs : (qs.map (fun q => sigma 1 (q ^ n.factorization q))).prod =
      ∏ q ∈ S, sigma 1 (q ^ n.factorization q) := by
    have := List.prod_toFinset (fun q => sigma 1 (q ^ n.factorization q)) hqs_nd
    rw [hqs_toFinset] at this
    exact this.symm
  have hm0_val : (1476225 : ℕ) = u0 := by simp only [u0, ha2]; norm_num
  have hsm0_val : (2745763 : ℕ) = sigma 1 (3 ^ 10) * sigma 1 (5 ^ n.factorization 5) := by
    rw [ha2, sigma_3_pow_10, sigma_five_sq]
  have hqs_prop : ∀ q ∈ qs, q.Prime ∧ 7 < q ∧ q ≠ 23 ∧ q ≠ 31 ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hqS := (hqs_mem q).mp hq
    have hq11 := hS_ge11 q hqS
    have hq_dvd_n := hS_dvd q hqS
    refine ⟨hS_prime q hqS, by clear * - hq11; omega, fun h => hnot23 (h ▸ hq_dvd_n),
      fun h => hnot31 (h ▸ hq_dvd_n), hS_epos q hqS⟩
  have hqs_35 : ∀ q ∈ qs, ¬ 3 ∣ sigma 1 (q ^ n.factorization q) ∧
      ¬ 5 ∣ sigma 1 (q ^ n.factorization q) := by
    intro q hq
    have hqS := (hqs_mem q).mp hq
    have hdvd : sigma 1 (q ^ n.factorization q) ∣ sigma 1 n := by
      rw [hsig_n]
      exact ((Finset.dvd_prod_of_mem _ hqS).mul_left _).mul_left _
    exact ⟨fun h => h3_sig_n (h.trans hdvd), fun h => hnot5_sig (h.trans hdvd)⟩
  have htake_def : ∀ k, 1 ≤ k → k < qs.length →
      2745763 * ((qs.take k).map (fun q => sigma 1 (q ^ n.factorization q))).prod <
        2 * (1476225 * ((qs.take k).map (fun q => q ^ n.factorization q)).prod) := by
    intro k hk1 hklen
    set qt := qs.take k
    have hqt_nd : qt.Nodup := hqs_nd.take
    have hqt_sub : qt.toFinset ⊆ S := by
      intro q hq
      exact (hqs_mem q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hqt_card : qt.toFinset.card < S.card := by
      rw [List.toFinset_card_of_nodup hqt_nd, List.length_take, Nat.min_eq_left (le_of_lt hklen)]
      clear * - hklen hqs_len hS_card
      omega
    set d := 1476225 * (qt.map (fun q => q ^ n.factorization q)).prod
    have hd_prod : (qt.map (fun q => q ^ n.factorization q)).prod =
        ∏ q ∈ qt.toFinset, q ^ n.factorization q :=
      (List.prod_toFinset _ hqt_nd).symm
    have hsd_prod : (qt.map (fun q => sigma 1 (q ^ n.factorization q))).prod =
        ∏ q ∈ qt.toFinset, sigma 1 (q ^ n.factorization q) :=
      (List.prod_toFinset _ hqt_nd).symm
    have hd_eq_u0 : d = u0 * ∏ q ∈ qt.toFinset, q ^ n.factorization q := by
      simp only [d, hm0_val, hd_prod]
    have hn_eq_u0 : n = u0 * P := by rw [hn_fac_prod]; simp only [u0]; rw [mul_assoc]
    have hd_dvd : d ∣ n := by
      rw [hn_eq_u0, hd_eq_u0]
      exact Nat.mul_dvd_mul_left u0 (Finset.prod_dvd_prod_of_subset qt.toFinset S _ hqt_sub)
    have hd_lt : d < n := by
      have hss : qt.toFinset ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hqt_sub, fun h => absurd (congrArg Finset.card h) (ne_of_lt hqt_card)⟩
      obtain ⟨q0, hq0S, hq0not⟩ := Finset.exists_of_ssubset hss
      have hP_split : P = (∏ q ∈ qt.toFinset, q ^ n.factorization q) *
          (∏ q ∈ S \ qt.toFinset, q ^ n.factorization q) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hqt_sub]
      have hrem_gt1 : 1 < ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q := by
        have hq0_in : q0 ∈ S \ qt.toFinset := Finset.mem_sdiff.mpr ⟨hq0S, hq0not⟩
        have h1 : 1 < q0 ^ n.factorization q0 := by
          have hq0_gt1 := (hS_prime q0 hq0S).one_lt
          have hq0_e := hS_epos q0 hq0S
          calc 1 < q0 := hq0_gt1
            _ = q0 ^ 1 := (pow_one q0).symm
            _ ≤ q0 ^ n.factorization q0 := Nat.pow_le_pow_right (hS_prime q0 hq0S).pos hq0_e
        have h2 : q0 ^ n.factorization q0 ≤ ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q :=
          Finset.single_le_prod' (fun q hq => Nat.one_le_pow _ _ (hS_prime q (Finset.mem_sdiff.mp hq).1).pos) hq0_in
        exact lt_of_lt_of_le h1 h2
      have hd_pos : 0 < d := by
        have hpos : 0 < ∏ q ∈ qt.toFinset, q ^ n.factorization q :=
          Finset.prod_pos fun q hq => pow_pos (hS_prime q (hqt_sub hq)).pos _
        rw [hd_eq_u0]
        exact Nat.mul_pos (by positivity) hpos
      have hn_eq_d : n = d * ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q := by
        calc n = u0 * P := hn_eq_u0
          _ = u0 * ((∏ q ∈ qt.toFinset, q ^ n.factorization q) * ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q) := by
            rw [hP_split]
          _ = (u0 * ∏ q ∈ qt.toFinset, q ^ n.factorization q) * ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q := by ring
          _ = d * ∏ q ∈ S \ qt.toFinset, q ^ n.factorization q := by rw [← hd_eq_u0]
      rw [hn_eq_d]
      exact lt_mul_of_one_lt_right hd_pos hrem_gt1
    have hd_def : sigma 1 d < 2 * d :=
      sigma_lt_two_mul_of_deficient (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
    have hsig_d : sigma 1 d = 2745763 * (qt.map (fun q => sigma 1 (q ^ n.factorization q))).prod := by
      have hcop_u0_qt : Nat.Coprime u0 (∏ q ∈ qt.toFinset, q ^ n.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqS := hqt_sub hq
        exact ((hS_prime q hqS).coprime_iff_not_dvd.mpr (hS_cop_u0 q hqS)).symm.pow_right _
      have hcop_3_5 : Nat.Coprime (3 ^ 10) (5 ^ n.factorization 5) :=
        ((by norm_num : Nat.Coprime 3 5).pow_left 10).pow_right _
      rw [hd_eq_u0, isMultiplicative_sigma.map_mul_of_coprime hcop_u0_qt,
        show u0 = 3 ^ 10 * 5 ^ n.factorization 5 from rfl,
        isMultiplicative_sigma.map_mul_of_coprime hcop_3_5, ← hsm0_val,
        sigma_prod_prime_pow qt.toFinset n.factorization (fun q hq => hS_prime q (hqt_sub hq)),
        ← hsd_prod]
    rw [← hsig_d]
    exact hd_def
  have hn_eq_qs : n = 1476225 * (qs.map (fun q => q ^ n.factorization q)).prod := by
    calc n = 3 ^ 10 * (5 ^ n.factorization 5 * P) := hn_fac_prod
      _ = u0 * P := by simp only [u0]; ring
      _ = 1476225 * (qs.map (fun q => q ^ n.factorization q)).prod := by rw [← hm0_val, ← hprod_qs]
  have hsig_eq_qs : sigma 1 n = 2745763 * (qs.map (fun q => sigma 1 (q ^ n.factorization q))).prod := by
    rw [hsig_n, ← hsig_qs, hsm0_val, mul_assoc]
  have hsz_qs : 1476225 * (qs.map (fun q => q ^ n.factorization q)).prod < LIMIT10 := by
    rw [← hn_eq_qs]
    have hlim : (10 ^ 21 : ℕ) = LIMIT10 := by simp only [LIMIT10]; norm_num
    rw [← hlim]; exact hn
  have hab_qs : 2 * (1476225 * (qs.map (fun q => q ^ n.factorization q)).prod) <
      2745763 * (qs.map (fun q => sigma 1 (q ^ n.factorization q))).prod := by
    rw [← hn_eq_qs, ← hsig_eq_qs]; exact h2n_lt_sig
  have hE_qs :
      2745763 * (qs.map (fun q => sigma 1 (q ^ n.factorization q))).prod -
        2 * (1476225 * (qs.map (fun q => q ^ n.factorization q)).prod) = 2 ∨
      2745763 * (qs.map (fun q => sigma 1 (q ^ n.factorization q))).prod -
        2 * (1476225 * (qs.map (fun q => q ^ n.factorization q)).prod) = 22 := by
    rw [← hn_eq_qs, ← hsig_eq_qs]; exact hE222
  exact checkDFS10_sound 7 1476225 2745763 7 primeList10 qs n.factorization
    (by omega) hqs_len (by norm_num) (by norm_num) (by omega)
    primeList10_suffix hqs_pw hqs_prop hqs_35
    htake_def hsz_qs hab_qs hE_qs checkDFS10_ok

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro n hn hodd hab hprim h3 hcard h5 hn7 hv3
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; have : 0 < 0 := hab; omega
  obtain ⟨m, hm_eq⟩ := h3
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm_eq; exact hn0 hm_eq
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := sigma_lt_two_mul_of_deficient (hprim m hm_prop)
  have hfac_n : n.factorization = (3 : ℕ).factorization + m.factorization := by
    rw [hm_eq]; exact Nat.factorization_mul (by norm_num) hm0
  have hm_v3 : m.factorization 3 = 9 := by
    have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by norm_num)
    have h := congrFun (congrArg DFunLike.coe hfac_n) 3
    simp only [Finsupp.add_apply, h33, hv3] at h; omega
  have hm_vp : ∀ p, p ≠ 3 → m.factorization p = n.factorization p := by
    intro p hp3
    have h3p : (3 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization (by norm_num)]; exact Finsupp.single_eq_of_ne hp3
    have h := congrFun (congrArg DFunLike.coe hfac_n) p
    simp only [Finsupp.add_apply, h3p, zero_add] at h; omega
  have hm_pf : m.primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hm0, Nat.mem_primeFactors_of_ne_zero hn0]
    by_cases hp3 : p = 3
    · subst hp3
      constructor
      · intro _; exact ⟨by norm_num, ⟨m, hm_eq⟩⟩
      · intro _; exact ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega)⟩
    · constructor
      · intro ⟨hp, hpd⟩; exact ⟨hp, hpd.trans ⟨3, by omega⟩⟩
      · intro ⟨hp, hpd⟩
        have hpos : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpd
        have hmpos : 0 < m.factorization p := by rw [hm_vp p hp3]; exact hpos
        exact ⟨hp, Nat.dvd_of_factorization_pos hmpos.ne'⟩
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
    exact Odd.of_dvd_nat hodd ((Nat.mem_primeFactors_of_ne_zero hn0).mp hmem).2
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
  set P := ∏ p ∈ S, p ^ n.factorization p
  have hn_fac_prod : n = 3 ^ 10 * (5 ^ n.factorization 5 * P) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hv3] at h
    exact h.symm
  have hm_fac_prod : m = 3 ^ 9 * (5 ^ n.factorization 5 * P) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)] at h
    have hprod : ∏ p ∈ S, p ^ m.factorization p = P :=
      Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
    rw [hprod] at h
    exact h.symm
  have hsig_m : sigma 1 m =
      sigma 1 (3 ^ 9) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hm0, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)]
    congr 2
    exact Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
  have hsig_n : sigma 1 n =
      sigma 1 (3 ^ 10) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hn0, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hv3]
  -- Step 1: Bound v_5(n) ≤ 3 and excess E = σ(n) - 2n
  have h5_le3 : n.factorization 5 ≤ 3 :=
    v5_le_three_of_v3_10 hn hm0 hm_def hS_card hS_prime hS_epos hn_fac_prod hm_fac_prod hsig_m
  set u := 5 ^ n.factorization 5 * P
  have hcop_310_u : Nat.Coprime (3 ^ 10) u := by
    have h35 : Nat.Coprime 3 (5 ^ n.factorization 5) := (by norm_num : Nat.Coprime 3 5).pow_right _
    have h3P : Nat.Coprime 3 P := Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (h35.mul_right h3P).pow_left 10
  have hcop_39_u : Nat.Coprime (3 ^ 9) u := by
    have h35 : Nat.Coprime 3 (5 ^ n.factorization 5) := (by norm_num : Nat.Coprime 3 5).pow_right _
    have h3P : Nat.Coprime 3 P := Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (h35.mul_right h3P).pow_left 9
  have hsig_n_u : sigma 1 n = sigma 1 (3 ^ 10) * sigma 1 u := by
    rw [hn_fac_prod, isMultiplicative_sigma.map_mul_of_coprime hcop_310_u]
  have hsig_m_u : sigma 1 m = sigma 1 (3 ^ 9) * sigma 1 u := by
    rw [hm_fac_prod, isMultiplicative_sigma.map_mul_of_coprime hcop_39_u]
  have hsig_u_lt : sigma 1 u < 2 * u := by
    have h1 : sigma 1 (3 ^ 9) * sigma 1 u < 2 * (3 ^ 9 * u) := by
      rw [← hsig_m_u, ← hm_fac_prod]; exact hm_def
    have h39 : (3 ^ 9 : ℕ) = 19683 := by norm_num
    rw [sigma_3_pow_9, h39] at h1
    linarith
  set E := sigma 1 n - 2 * n
  have h2n_lt_sig : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  have hE_lt_sig_u : E < sigma 1 u := by
    have h3m_lt : 3 * sigma 1 m < 2 * n := by linarith [hm_def, hm_eq]
    rw [hsig_m_u, sigma_3_pow_9] at h3m_lt
    have hsn : sigma 1 n = 88573 * sigma 1 u := by rw [hsig_n_u, sigma_3_pow_10]
    exact Nat.sub_lt_left_of_lt_add (le_of_lt h2n_lt_sig) (by linarith)
  have hE_lt_n : E < n := by
    have hu_pos : 0 < u := by
      have hPpos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (hS_prime p hp).pos _)
      positivity
    have h1 : 2 * u < 3 ^ 10 * u := Nat.mul_lt_mul_of_pos_right (by norm_num) hu_pos
    rw [← hn_fac_prod] at h1
    exact lt_trans (lt_trans hE_lt_sig_u hsig_u_lt) h1
  -- Common max-prime peeling setup
  set u0 := 3 ^ 10 * 5 ^ n.factorization 5
  have hu0_pos : 0 < u0 := by positivity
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
  set P' := ∏ p ∈ S', p ^ n.factorization p
  have hP_eq : P = pmax ^ n.factorization pmax * P' :=
    (Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hpmax_mem).symm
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
  have hP'_pos : 0 < P' := by clear * - hP'_ge; omega
  have hpmax_not_dvd : ¬ pmax ∣ (u0 * P') := by
    intro hdvd
    have hpP := hS_prime pmax hpmax_mem
    rcases hpP.dvd_mul.mp hdvd with h1 | h2
    · exact hS_cop_u0 pmax hpmax_mem h1
    · obtain ⟨p, hpS', hqp⟩ := (hpP.prime.dvd_finsetProd_iff _).mp h2
      have hqp' := hpP.dvd_of_dvd_pow hqp
      have heq := (Nat.prime_dvd_prime_iff_eq hpP (hS_prime p (Finset.mem_of_mem_erase hpS'))).mp hqp'
      exact (Finset.mem_erase.mp hpS').1 heq.symm
  have hprod_sq_S' : ∀ p ∈ S', 3 ^ 10 * 5 ^ n.factorization 5 * (p * p * 692835) ≤ n := fun p hp => by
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
    have hprod_le_P : ∏ q ∈ S, q ≤ P := by
      refine Finset.prod_le_prod' fun q hq => ?_
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (hS_prime q hq).pos (hS_epos q hq)
    calc 3 ^ 10 * 5 ^ n.factorization 5 * (p * p * 692835)
        = 3 ^ 10 * (5 ^ n.factorization 5 * (p * p * 692835)) := by ring
      _ ≤ 3 ^ 10 * (5 ^ n.factorization 5 * P) :=
        Nat.mul_le_mul_left (3 ^ 10) (Nat.mul_le_mul_left (5 ^ n.factorization 5) (hprod_S.trans hprod_le_P))
      _ = n := hn_fac_prod.symm
  have hprod_max : 3 ^ 10 * 5 ^ n.factorization 5 * (pmax * 14549535) ≤ n := by
    have hpmax_le_pow : pmax ≤ pmax ^ n.factorization pmax := by
      calc pmax = pmax ^ 1 := (pow_one pmax).symm
        _ ≤ pmax ^ n.factorization pmax :=
          Nat.pow_le_pow_right (hS_prime pmax hpmax_mem).pos (hS_epos pmax hpmax_mem)
    have hP_lb : pmax * 14549535 ≤ P := by rw [hP_eq]; exact Nat.mul_le_mul hpmax_le_pow hP'_ge
    calc 3 ^ 10 * 5 ^ n.factorization 5 * (pmax * 14549535)
        = 3 ^ 10 * (5 ^ n.factorization 5 * (pmax * 14549535)) := by ring
      _ ≤ 3 ^ 10 * (5 ^ n.factorization 5 * P) :=
        Nat.mul_le_mul_left (3 ^ 10) (Nat.mul_le_mul_left (5 ^ n.factorization 5) hP_lb)
      _ = n := hn_fac_prod.symm
  -- Branch split: `3 ∣ sigma 1 n` vs `¬ 3 ∣ sigma 1 n`
  by_cases h3_sig_n : 3 ∣ sigma 1 n
  · -- Branch 1: `3 ∣ σ(n)` -> ordered `Covers3` lifting from `baseSet 10`
    have hD0 : Covers3 u0.divisors 236193 := by
      intro z hz h3z
      obtain ⟨T, hT, hsum⟩ := baseSet_covers3_10 z hz h3z
      have h3105_dvd : 3 ^ 10 * 5 ∣ u0 :=
        Nat.mul_dvd_mul_left (3 ^ 10) (dvd_pow_self 5 (by omega))
      refine ⟨T, ?_, hsum⟩
      intro x hx
      have hx' := Nat.mem_divisors.mp (baseSet_subset_divisors 10 (hT hx))
      exact Nat.mem_divisors.mpr ⟨hx'.1.trans h3105_dvd, Nat.ne_of_gt hu0_pos⟩
    have hS'_bound : ∀ p ∈ S', 3 * p - 3 ≤ 236193 := fun p hp => by
      have h5_le : 5 ≤ 5 ^ n.factorization 5 := by
        calc (5 : ℕ) = 5 ^ 1 := by norm_num
          _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5_epos
      have hmul : 3 ^ 10 * 5 * (p * p * 692835) ≤ n := by
        have h1 : 3 ^ 10 * 5 * (p * p * 692835) ≤ 3 ^ 10 * 5 ^ n.factorization 5 * (p * p * 692835) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5_le)
        exact h1.trans (hprod_sq_S' p hp)
      have hlt : 59049 * 5 * (p * p * 692835) < 1000000000000000000000 := by
        have h310 : (3 ^ 10 : ℕ) = 59049 := by norm_num
        have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
        rw [← h310, ← h1021]; exact lt_of_le_of_lt hmul hn
      have hp_ub : p ≤ 70000 := by
        by_contra hgt
        have hge : 70001 ≤ p := by omega
        have hsq : 70001 * 70001 ≤ p * p := Nat.mul_le_mul hge hge
        have : 59049 * 5 * (70001 * 70001 * 692835) ≤ 59049 * 5 * (p * p * 692835) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
        have hbig : 1000000000000000000000 ≤ 59049 * 5 * (70001 * 70001 * 692835) := by norm_num
        linarith
      clear * - hp_ub; omega
    have hD_S' : Covers3 (u0 * P').divisors (236193 * P') :=
      covers3_mul_finset_prime_pow S' n.factorization hu0_pos hD0
        (fun p hp => hS_prime p (Finset.mem_of_mem_erase hp))
        (fun p hp => hS_cop_u0 p (Finset.mem_of_mem_erase hp))
        hS'_bound
    have hpmax_bound : 3 * pmax - 3 ≤ 236193 * P' := by
      have h5_le : 5 ≤ 5 ^ n.factorization 5 := by
        calc (5 : ℕ) = 5 ^ 1 := by norm_num
          _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5_epos
      have hmul : 3 ^ 10 * 5 * (pmax * 14549535) ≤ n :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5_le)).trans hprod_max
      have hlt : 59049 * 5 * (pmax * 14549535) < 1000000000000000000000 := by
        have h310 : (3 ^ 10 : ℕ) = 59049 := by norm_num
        have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
        rw [← h310, ← h1021]; exact lt_of_le_of_lt hmul hn
      have h1 : pmax ≤ 235000000 := by clear * - hlt; omega
      have h2 : 236193 * 14549535 ≤ 236193 * P' := Nat.mul_le_mul_left _ hP'_ge
      have h3 : 3 * 235000000 ≤ 236193 * 14549535 := by norm_num
      clear * - h1 h2 h3; omega
    have hDn : Covers3 n.divisors (236193 * P) := by
      have hstep := covers3_mul_prime_pow (e := n.factorization pmax) (hS_prime pmax hpmax_mem)
        (Nat.mul_pos hu0_pos hP'_pos) hpmax_not_dvd hD_S' hpmax_bound
      have heq1 : u0 * P' * pmax ^ n.factorization pmax = n := by
        calc u0 * P' * pmax ^ n.factorization pmax
            = 3 ^ 10 * (5 ^ n.factorization 5 * (pmax ^ n.factorization pmax * P')) := by
              simp only [u0]; ring
          _ = 3 ^ 10 * (5 ^ n.factorization 5 * P) := by rw [← hP_eq]
          _ = n := hn_fac_prod.symm
      have heq2 : 236193 * P' * pmax ^ n.factorization pmax = 236193 * P := by
        rw [hP_eq]; ring
      rw [heq1, heq2] at hstep; exact hstep
    have hE_le_L : E ≤ 236193 * P := by
      have h5a_le : 5 ^ n.factorization 5 ≤ 125 := by
        calc 5 ^ n.factorization 5 ≤ 5 ^ 3 := Nat.pow_le_pow_right (by norm_num) h5_le3
          _ = 125 := by norm_num
      have hu_le : u ≤ 125 * P := Nat.mul_le_mul_right P h5a_le
      have h1 : E < 250 * P := by linarith [hE_lt_sig_u, hsig_u_lt, hu_le]
      have h2 : 250 * P ≤ 236193 * P := Nat.mul_le_mul_right P (by norm_num)
      exact le_trans (le_of_lt h1) h2
    have h3_dvd_E : 3 ∣ E := Nat.dvd_sub h3_sig_n (dvd_mul_of_dvd_right ⟨m, hm_eq⟩ 2)
    obtain ⟨T, hT_div, hT_sum⟩ := hDn E hE_le_L h3_dvd_E
    exact pseudoperfect_of_proper_subset_sum_E hn0 hab T hT_div hT_sum hE_lt_n
  · -- Branch 2: `¬ 3 ∣ σ(n)` -> `v_5(n) = 2` (`25 ‖ n`)
    have ha2 : n.factorization 5 = 2 := by
      have hne1 : n.factorization 5 ≠ 1 := by
        intro h1; apply h3_sig_n
        rw [hsig_n, h1, pow_one, sigma_five]
        exact ⟨sigma 1 (3 ^ 10) * (2 * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)), by ring⟩
      have hne3 : n.factorization 5 ≠ 3 := by
        intro h3'; apply h3_sig_n
        rw [hsig_n, h3', sigma_five_cube]
        exact ⟨sigma 1 (3 ^ 10) * (52 * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)), by ring⟩
      omega
    have hu0_eq : u0 = 3 ^ 10 * 25 := by simp only [u0, ha2]; norm_num
    -- Prove `2 ∣ E` (since `n` is not a square)
    have h2_E : 2 ∣ E := by
      have hex_odd : ∃ p ∈ S, Odd (n.factorization p) := by
        by_contra hall
        push Not at hall
        have hall_ge2 : ∀ p ∈ S, 2 ≤ n.factorization p := fun p hp => by
          have hev := Nat.not_odd_iff_even.mp (hall p hp)
          have h1 := hS_epos p hp
          obtain ⟨k, hk⟩ := hev
          omega
        have hprod7 : 334639305 ≤ ∏ q ∈ S, q := by
          have h := prod_odd_ge_of_card 7 S 11 hS_card hS_odd hS_ge11
          rw [prod_seven_odd] at h; exact h
        have hsq_le : (∏ q ∈ S, q) ^ 2 ≤ P := by
          rw [← Finset.prod_pow]
          refine Finset.prod_le_prod' fun q hq =>
            Nat.pow_le_pow_right (hS_prime q hq).pos (hall_ge2 q hq)
        have hmul : 3 ^ 10 * 25 * 334639305 ^ 2 ≤ n := by
          rw [hn_fac_prod]; simp only [u]; rw [ha2]
          have h25 : (5 ^ 2 : ℕ) = 25 := by norm_num
          rw [h25]
          have h1 := Nat.mul_le_mul_left (3 ^ 10) (Nat.mul_le_mul_left 25 ((Nat.pow_le_pow_left hprod7 2).trans hsq_le))
          linarith
        have hbig : 10 ^ 21 ≤ 3 ^ 10 * 25 * 334639305 ^ 2 := by norm_num
        exact not_lt_of_ge (hbig.trans hmul) hn
      obtain ⟨p, hpS, hpodd⟩ := hex_odd
      have h2_sig_p : 2 ∣ sigma 1 (p ^ n.factorization p) := by
        obtain ⟨k, hk⟩ := hpodd
        rw [hk, sigma_one_apply_prime_pow (hS_prime p hpS)]
        have hpar : ∀ j, 2 ∣ ∑ i ∈ Finset.range (2 * j + 2), p ^ i := by
          intro j
          induction j with
          | zero =>
            simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.range_zero,
              Finset.sum_empty, zero_add, pow_zero, pow_one]
            obtain ⟨r, hr⟩ := hS_odd p hpS
            exact ⟨r + 1, by omega⟩
          | succ j ih =>
            have h1 : 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 := by omega
            rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
            have hpair : 2 ∣ p ^ (2 * j + 2) + p ^ (2 * j + 2 + 1) := by
              have hfac : p ^ (2 * j + 2) + p ^ (2 * j + 2 + 1) = p ^ (2 * j + 2) * (1 + p) := by
                rw [pow_succ]; ring
              rw [hfac]
              obtain ⟨r, hr⟩ := hS_odd p hpS
              exact dvd_mul_of_dvd_right ⟨r + 1, by omega⟩ _
            have := dvd_add ih hpair
            simpa [add_assoc] using this
        exact hpar k
      have h2_sig_n : 2 ∣ sigma 1 n := by
        rw [hsig_n]
        have hdvd := h2_sig_p.trans (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ n.factorization q)) hpS)
        exact hdvd.mul_left _ |>.mul_left _
      exact Nat.dvd_sub h2_sig_n (dvd_mul_right 2 n)
    by_cases hE23 : 23 ≤ E
    · -- Branch 2A (E ≥ 23): ordered `CoversI` lifting from `baseSet2 10`
      have hD0 : CoversI u0.divisors 1180980 := by
        intro z hz1 hz2
        obtain ⟨T, hT, hsum⟩ := baseSet2_coversI_10 z hz1 hz2
        rw [hu0_eq]
        exact ⟨T, hT.trans (baseSet2_subset_divisors 10), hsum⟩
      have hS'_bound : ∀ p ∈ S', 23 * p + 22 ≤ 1180980 := fun p hp => by
        have hmul := hprod_sq_S' p hp
        rw [ha2] at hmul
        have hlt : 59049 * 25 * (p * p * 692835) < 1000000000000000000000 := by
          have h310 : (3 ^ 10 : ℕ) = 59049 := by norm_num
          have h52 : (5 ^ 2 : ℕ) = 25 := by norm_num
          have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
          rw [← h310, ← h52, ← h1021]; exact lt_of_le_of_lt hmul hn
        have hp_ub : p ≤ 32000 := by
          by_contra hgt
          have hge : 32001 ≤ p := by omega
          have hsq : 32001 * 32001 ≤ p * p := Nat.mul_le_mul hge hge
          have : 59049 * 25 * (32001 * 32001 * 692835) ≤ 59049 * 25 * (p * p * 692835) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
          have hbig : 1000000000000000000000 ≤ 59049 * 25 * (32001 * 32001 * 692835) := by norm_num
          linarith
        clear * - hp_ub; omega
      have hD_S' : CoversI (u0 * P').divisors (1180980 * P') :=
        coversI_mul_finset_prime_pow S' n.factorization hu0_pos hD0
          (fun p hp => hS_prime p (Finset.mem_of_mem_erase hp))
          (fun p hp => hS_cop_u0 p (Finset.mem_of_mem_erase hp))
          hS'_bound
      have hpmax_bound : 23 * pmax + 22 ≤ 1180980 * P' := by
        have hmul := hprod_max
        rw [ha2] at hmul
        have hlt : 59049 * 25 * (pmax * 14549535) < 1000000000000000000000 := by
          have h310 : (3 ^ 10 : ℕ) = 59049 := by norm_num
          have h52 : (5 ^ 2 : ℕ) = 25 := by norm_num
          have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
          rw [← h310, ← h52, ← h1021]; exact lt_of_le_of_lt hmul hn
        have h1 : pmax ≤ 47000000 := by clear * - hlt; omega
        have h2 : 1180980 * 14549535 ≤ 1180980 * P' := Nat.mul_le_mul_left _ hP'_ge
        have h3 : 23 * 47000000 + 22 ≤ 1180980 * 14549535 := by norm_num
        clear * - h1 h2 h3; omega
      have hDn : CoversI n.divisors (1180980 * P) := by
        have hstep := coversI_mul_prime_pow (e := n.factorization pmax) (hS_prime pmax hpmax_mem)
          (Nat.mul_pos hu0_pos hP'_pos) hpmax_not_dvd hD_S' hpmax_bound
        have heq1 : u0 * P' * pmax ^ n.factorization pmax = n := by
          calc u0 * P' * pmax ^ n.factorization pmax
              = 3 ^ 10 * (5 ^ n.factorization 5 * (pmax ^ n.factorization pmax * P')) := by
                simp only [u0]; ring
            _ = 3 ^ 10 * (5 ^ n.factorization 5 * P) := by rw [← hP_eq]
            _ = n := hn_fac_prod.symm
        have heq2 : 1180980 * P' * pmax ^ n.factorization pmax = 1180980 * P := by
          rw [hP_eq]; ring
        rw [heq1, heq2] at hstep; exact hstep
      have hE_le_L : E ≤ 1180980 * P := by
        have hu_eq : u = 25 * P := by simp only [u, ha2]; norm_num
        have h1 : E < 50 * P := by linarith [hE_lt_sig_u, hsig_u_lt, hu_eq]
        have h2 : 50 * P ≤ 1180980 * P := Nat.mul_le_mul_right P (by norm_num)
        exact le_trans (le_of_lt h1) h2
      obtain ⟨T, hT_div, hT_sum⟩ := hDn E hE23 hE_le_L
      exact pseudoperfect_of_proper_subset_sum_E hn0 hab T hT_div hT_sum hE_lt_n
    · -- E < 23 and 2 ∣ E and 0 < E -> either E ∈ {4,6,8,10,12,14,16,18,20} or E ∈ {2, 22}
      have hE_pos : 0 < E := by simp only [E]; clear * - h2n_lt_sig; omega
      by_cases hE222 : E = 2 ∨ E = 22
      · exfalso
        have hS_dvd : ∀ p ∈ S, p ∣ n := fun p hp =>
          ((Nat.mem_primeFactors_of_ne_zero hn0).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).2
        exact branch2B_contra hn hn0 h2n_lt_sig hprim h5 hS_card hS_prime hS_ge11 hS_epos hS_dvd
          hS_cop_u0 ha2 hn_fac_prod hsig_n h3_sig_n hE222
      · -- E ∈ {4, 6, 8, 10, 12, 14, 16, 18, 20} -> directly covered by `baseSet2 3 ⊆ n.divisors`
        have hE_in : E ∈ ([4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ) := by
          obtain ⟨k, hk⟩ := h2_E
          have hcases : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10 ∨ E = 12 ∨ E = 14 ∨ E = 16 ∨ E = 18 ∨ E = 20 := by
            clear * - hE23 hE_pos hE222 hk
            omega
          rcases hcases with h | h | h | h | h | h | h | h | h <;> simp [h]
        obtain ⟨T, hT3, hT_sum⟩ := baseSet2_covers_evens hE_in
        have hT_div : T ⊆ n.divisors := by
          intro x hx
          have hx10 := baseSet2_subset_divisors 10 (baseSet2_mono (by omega) (hT3 hx))
          obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hx10
          have hu0_dvd : 3 ^ 10 * 25 ∣ n := by
            rw [hn_fac_prod]; simp only [u]; rw [ha2]
            have h25 : (5 ^ 2 : ℕ) = 25 := by norm_num
            rw [h25, ← mul_assoc]
            exact dvd_mul_right _ P
          exact Nat.mem_divisors.mpr ⟨hdvd.trans hu0_dvd, hn0⟩
        exact pseudoperfect_of_proper_subset_sum_E hn0 hab T hT_div hT_sum hE_lt_n
