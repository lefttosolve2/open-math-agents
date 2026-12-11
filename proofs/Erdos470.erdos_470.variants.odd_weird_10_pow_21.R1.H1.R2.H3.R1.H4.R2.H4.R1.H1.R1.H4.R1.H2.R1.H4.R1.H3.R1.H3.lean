import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3

Let `n < 10 ^ 21` be an odd primitive abundant number with 9 distinct prime factors, `3 ^ 8 ‖ n`,
`5 ∣ n`, and `¬ 7 ∣ n`. Write `n = 3 ^ 8 * m` with `3 ∤ m`, and `m = 5 ^ b * q` with `5 ∤ q`,
so `q` has 7 distinct odd prime factors `p1 < p2 < p3 < p4 < p5 < p6 < p7`.
Since `(n / 3).Deficient`, we have `3280 * σ(m) < 4374 * m`, so `2 * e < 2 * σ(m) < 3 * m`
where `e := σ(n) - 2 * n`.

We split into three cases:
1. `3 ∣ σ(m)`: then `3 ∣ e`. Subset sums of `{3 ^ i, 5 * 3 ^ i : 0 ≤ i ≤ 8}` cover every
   multiple of 3 up to `3 * k0` where `k0 = 4 * 3 ^ 7 - 1 = 8747`. Using `covers_of_goodDiv_scaled`
   (handling `p7 > k0` for any exponent `e7 ≥ 1`, and `k0 < p6 < p7` where `e6 = e7 = 1`),
   we cover all multiples of 3 up to `2 * m` by proper divisors of `n`, proving `n.Pseudoperfect`.
2. `¬ 3 ∣ σ(m)` and `e ∉ {2, 22}`: then `5 ^ 2 ∣ m`, `¬ 11 ∣ q`, `¬ 13 ∣ q` (by primitivity of
   `3 ^ 8 * 5 ^ 2 * 11` and `3 ^ 8 * 5 ^ 2 * 13`), and `2 ∣ e` (since `m` cannot be a square).
   Subset sums of `{3 ^ i, 5 * 3 ^ i, 25 * 3 ^ i : 0 ≤ i ≤ 8}` cover `[0, 20 * 3 ^ 8] \ {2, 7, 11, 22}`.
   Using `2 * e < 3 * m` and `covers2_of_goodDiv2_scaled` with threshold `B = 5600`, we cover
   `[23, e]` by proper divisors of `n`, proving `n.Pseudoperfect`.
3. `¬ 3 ∣ σ(m)` and `e ∈ {2, 22}`: since `5 ∣ m`, we have `¬ 5 ∣ σ(m)`. Combining `(n / 3).Deficient`
   with weighted AM-GM (`amgm_tail_bound`) and unique determination `p7 = num / d + 1` for `e7 ≥ 2`,
   a 4084-node certified branch-and-bound kernel check refutes all remaining cases.
-/

namespace OMA.E470C9A8

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 6561                    -- 3 ^ 8
private def SIG3 : ℕ := 9841                  -- (3 ^ 9 - 1) / 2 = 13 * 757
private def P3_PREV : ℕ := 2187               -- 3 ^ 7
private def SIG3_PREV : ℕ := 3280             -- (3 ^ 8 - 1) / 2
private def MAX_M : ℕ := 152415790275872580   -- (10 ^ 21 - 1) / 3 ^ 8

private def sigPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * listProd xs

private def listSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => sigPow p e * listSig xs

private def TailValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nextP, (p, e) :: xs =>
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ ¬ 3 ∣ sigPow p e ∧ ¬ 5 ∣ sigPow p e ∧ TailValid (p + 2) xs

private lemma sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_abundant_iff {n : ℕ} : n.Abundant ↔ 2 * n < sigma n := by
  rw [Nat.Abundant, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_deficient_iff {n : ℕ} : n.Deficient ↔ sigma n < 2 * n := by
  rw [Nat.Deficient, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = sigPow p e := by
  simp [sigma, sigPow, ArithmeticFunction.sigma_apply_prime_pow hp]

private lemma sigPow_succ (p e : ℕ) : sigPow p (e + 1) = sigPow p e + p ^ (e + 1) := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_one (p : ℕ) : sigPow p 1 = 1 + p := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_two (p : ℕ) : sigPow p 2 = 1 + p + p * p := by
  simp [sigPow, Finset.sum_range_succ, pow_two]

private lemma sigPow_ge_two_terms {p e : ℕ} (he : 1 ≤ e) :
    p ^ (e - 1) + p ^ e ≤ sigPow p e := by
  have heq : e = (e - 1) + 1 := by omega
  conv_rhs => rw [heq, sigPow_succ, ← heq]
  have h1 : p ^ (e - 1) ≤ sigPow p (e - 1) := by
    have hmem : e - 1 ∈ range (e - 1 + 1) := mem_range.mpr (by omega)
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

private lemma sigPow_ge_one_add_last {p k : ℕ} (hk : 1 ≤ k) :
    1 + p ^ k ≤ sigPow p k := by
  have h0 : 0 ∈ range (k + 1) := mem_range.mpr (by omega)
  have hk_mem : k ∈ range (k + 1) := mem_range.mpr (by omega)
  have hsub : ({0, k} : Finset ℕ) ⊆ range (k + 1) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p ^ i) hsub (fun _ _ _ => Nat.zero_le _)
  have hne : (0 : ℕ) ≠ k := by omega
  simpa [sigPow, Finset.sum_pair hne] using hle

private lemma sigPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigPow p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [sigPow]
    omega
  | succ e ih =>
    rw [sigPow_succ, add_mul]
    have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p ^ (e + 1) * (p - 1 + 1) = p ^ (e + 2) := by
        rw [Nat.sub_add_cancel hp]; ring
      linarith
    linarith

private lemma two_mul_sigma_three_pow (a : ℕ) :
    2 * sigma (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [sigma_prime_pow_eq (by decide : Nat.Prime 3)]
  have h := sigPow_mul_pred 3 a (by decide)
  linarith

private lemma sigma_three_pow_succ (a : ℕ) :
    sigma (3 ^ (a + 1)) = 3 * sigma (3 ^ a) + 1 := by
  have h1 := two_mul_sigma_three_pow a
  have h2 := two_mul_sigma_three_pow (a + 1)
  have h3 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ, mul_comm]
  omega

private lemma sigma_three_pow_8 : sigma (3 ^ 8) = SIG3 := by
  have h := two_mul_sigma_three_pow 8
  have hval : 2 * SIG3 + 1 = 3 ^ 9 := by norm_num [SIG3]
  omega

private lemma sigma_three_pow_7 : sigma (3 ^ 7) = SIG3_PREV := by
  have h := two_mul_sigma_three_pow 7
  have hval : 2 * SIG3_PREV + 1 = 3 ^ 8 := by norm_num [SIG3_PREV]
  omega

private lemma sigPow_mul_pred_lt {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigPow p e * (q - 1) < p ^ e * q := by
  have h1 := sigPow_mul_pred p e (by omega)
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by
    rw [← pow_succ]
    omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

private lemma three_dvd_sigPow_of_mod_two_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ sigPow p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    change 3 ∣ sigPow p 1
    rw [sigPow_one]
    omega
  | succ k ih =>
    have hstep : sigPow p (2 * (k + 1) + 1) =
        sigPow p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, sigPow_succ, h2, sigPow_succ]
      ring
    rw [hstep]
    apply dvd_add ih
    exact dvd_mul_of_dvd_right (by omega : 3 ∣ 1 + p) _

private lemma two_dvd_sigPow_of_odd_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigPow p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    change 2 ∣ sigPow p 1
    rw [sigPow_one]
    obtain ⟨t, rfl⟩ := hp
    omega
  | succ k ih =>
    have hstep : sigPow p (2 * (k + 1) + 1) =
        sigPow p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, sigPow_succ, h2, sigPow_succ]
      ring
    rw [hstep]
    apply dvd_add ih
    obtain ⟨t, rfl⟩ := hp
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ 1 + (2 * t + 1)) _

private lemma dvd_sigma_of_mem_primeFactors {m p : ℕ} (hm : m ≠ 0) (hp : p ∈ m.primeFactors) :
    sigma (p ^ m.factorization p) ∣ sigma m := by
  let f : ℕ → ℕ := fun r => r ^ m.factorization r
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hm_eq : m = f p * ∏ r ∈ m.primeFactors.erase p, f r := by
    have h1 := Nat.prod_primeFactors_pow_factorization hm
    rw [← Finset.mul_prod_erase _ _ hp] at h1
    exact h1
  have hcop : Nat.Coprime (f p) (∏ r ∈ m.primeFactors.erase p, f r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr' := Finset.mem_erase.mp hr
    exact ((Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors hr'.2)).mpr hr'.1.symm).pow _ _
  conv_rhs => rw [hm_eq, sigma_mul_of_coprime hcop]
  exact dvd_mul_right _ _

private lemma sigma_prod_bound_q {q p1 : ℕ} (hq : q ≠ 0) (hp1 : 2 ≤ p1)
    (hmin : ∀ p ∈ q.primeFactors, p1 ≤ p) :
    sigma q * (p1 - 1) ^ q.primeFactors.card ≤ q * p1 ^ q.primeFactors.card := by
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p1 ≤ p) →
      sigma (∏ p ∈ S, p ^ q.factorization p) * (p1 - 1) ^ S.card ≤
      (∏ p ∈ S, p ^ q.factorization p) * p1 ^ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp [sigma]
    | @insert p S hpS ih =>
      intro hS
      have hpp : p.Prime := (hS p (mem_insert_self p S)).1
      have hple : p1 ≤ p := (hS p (mem_insert_self p S)).2
      have hS' : ∀ r ∈ S, r.Prime ∧ p1 ≤ r := fun r hr => hS r (mem_insert_of_mem hr)
      have hcop : Nat.Coprime (p ^ q.factorization p) (∏ r ∈ S, r ^ q.factorization r) := by
        apply Nat.Coprime.prod_right
        intro r hr
        have hne : p ≠ r := fun h => hpS (h ▸ hr)
        exact ((Nat.coprime_primes hpp (hS' r hr).1).mpr hne).pow _ _
      rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS,
        sigma_mul_of_coprime hcop, sigma_prime_pow_eq hpp, pow_succ, pow_succ]
      have hstep : sigPow p (q.factorization p) * (p1 - 1) ≤ p ^ q.factorization p * p1 :=
        (sigPow_mul_pred_lt hp1 hple).le
      have hih := ih hS'
      have hmul := Nat.mul_le_mul hstep hih
      calc sigPow p (q.factorization p) * sigma (∏ x ∈ S, x ^ q.factorization x) * ((p1 - 1) ^ S.card * (p1 - 1))
          = (sigPow p (q.factorization p) * (p1 - 1)) * (sigma (∏ x ∈ S, x ^ q.factorization x) * (p1 - 1) ^ S.card) := by ring
        _ ≤ (p ^ q.factorization p * p1) * ((∏ x ∈ S, x ^ q.factorization x) * p1 ^ S.card) := hmul
        _ = p ^ q.factorization p * (∏ x ∈ S, x ^ q.factorization x) * (p1 ^ S.card * p1) := by ring
  have h := haux q.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hmin p hp⟩)
  rwa [← Nat.prod_primeFactors_pow_factorization hq] at h

private lemma pseudoperfect_of_excess_subset {n : ℕ} (hn_pos : 0 < n)
    (s : Finset ℕ) (hs_sub : s ⊆ n.properDivisors) (hs_sum : ∑ x ∈ s, x = sigma n - 2 * n)
    (hab : 2 * n < sigma n) : n.Pseudoperfect := by
  refine ⟨hn_pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsum_split : ∑ x ∈ n.properDivisors \ s, x + ∑ x ∈ s, x = ∑ x ∈ n.properDivisors, x :=
    Finset.sum_sdiff hs_sub
  have hsum_all : ∑ x ∈ n.properDivisors, x + n = sigma n := by
    rw [sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/- ### Branch 1: Algebraic subset-sum covering when `3 ∣ σ(m)` -/

private def baseSet (a : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i => 3 ^ i) ∪ (range (a + 1)).image (fun i => 5 * 3 ^ i)

private lemma mem_baseSet_dvd {a x : ℕ} (hx : x ∈ baseSet a) : x ∣ 3 ^ a * 5 := by
  simp only [baseSet, mem_union, mem_image, mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (Nat.pow_dvd_pow 3 (by omega : i ≤ a)).trans (dvd_mul_right _ _)
  · rw [mul_comm]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) 5

private def Reach (a k : ℕ) : Prop :=
  ∃ s ⊆ baseSet a, ∑ x ∈ s, x = k

private lemma reach_zero (a : ℕ) : Reach a 0 :=
  ⟨∅, empty_subset _, by simp⟩

private lemma reach_one (a : ℕ) : Reach a 1 := by
  refine ⟨{1}, ?_, by simp⟩
  intro x hx
  simp only [mem_singleton] at hx
  subst hx
  simp only [baseSet, mem_union, mem_image, mem_range]
  exact Or.inl ⟨0, by omega, by simp⟩

private lemma reach_step {a y d : ℕ} (hy : Reach a y)
    (hd : d = 0 ∨ d = 1 ∨ d = 5 ∨ d = 6) : Reach (a + 1) (3 * y + d) := by
  obtain ⟨s, hs_sub, hs_sum⟩ := hy
  let s' : Finset ℕ := s.image (fun x => 3 * x)
  have hs'_sub : s' ⊆ baseSet (a + 1) := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxb := hs_sub hx
    simp only [baseSet, mem_union, mem_image, mem_range] at hxb ⊢
    rcases hxb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [pow_succ, mul_comm]⟩
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
  have hs'_sum : ∑ z ∈ s', z = 3 * y := by
    rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hs_sum]
  have hs'_dvd : ∀ z ∈ s', 3 ∣ z := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact dvd_mul_right 3 x
  have h1_mem : 1 ∈ baseSet (a + 1) := by
    simp only [baseSet, mem_union, mem_image, mem_range]
    exact Or.inl ⟨0, by omega, by simp⟩
  have h5_mem : 5 ∈ baseSet (a + 1) := by
    simp only [baseSet, mem_union, mem_image, mem_range]
    exact Or.inr ⟨0, by omega, by simp⟩
  have h1_not : 1 ∉ s' := fun h => by have := hs'_dvd 1 h; omega
  have h5_not : 5 ∉ s' := fun h => by have := hs'_dvd 5 h; omega
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨s', hs'_sub, by omega⟩
  · refine ⟨insert 1 s', insert_subset h1_mem hs'_sub, ?_⟩
    rw [sum_insert h1_not, hs'_sum]; omega
  · refine ⟨insert 5 s', insert_subset h5_mem hs'_sub, ?_⟩
    rw [sum_insert h5_not, hs'_sum]; omega
  · refine ⟨insert 1 (insert 5 s'), insert_subset h1_mem (insert_subset h5_mem hs'_sub), ?_⟩
    have h1_not2 : 1 ∉ insert 5 s' := by
      simp only [mem_insert, not_or]
      exact ⟨by decide, h1_not⟩
    rw [sum_insert h1_not2, sum_insert h5_not, hs'_sum]; omega

private lemma reach_or_sub_two : ∀ a k, k < 4 * 3 ^ a → Reach a k ∨ (2 ≤ k ∧ Reach a (k - 2))
  | 0, k, hk => by
    have hk4 : k < 4 := by simpa using hk
    interval_cases k
    · exact Or.inl (reach_zero 0)
    · exact Or.inl (reach_one 0)
    · exact Or.inr ⟨by decide, reach_zero 0⟩
    · exact Or.inr ⟨by decide, reach_one 0⟩
  | a + 1, k, hk => by
    have hq_lt : k / 3 < 4 * 3 ^ a := by
      have : 4 * 3 ^ (a + 1) = 3 * (4 * 3 ^ a) := by rw [pow_succ]; ring
      omega
    have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
    have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    rcases reach_or_sub_two a (k / 3) hq_lt with h1 | ⟨hq2, h2⟩
    · interval_cases hr : k % 3
      · exact Or.inl (by rw [hdiv]; exact reach_step h1 (Or.inl rfl))
      · exact Or.inl (by rw [hdiv]; exact reach_step h1 (Or.inr (Or.inl rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3) + 0 := by omega
        rw [heq]
        exact reach_step h1 (Or.inl rfl)
    · interval_cases hr : k % 3
      · refine Or.inl ?_
        have heq : k = 3 * (k / 3 - 2) + 6 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3 - 2) + 5 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inl rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3 - 2) + 6 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))

private lemma reach_three_mul {a k : ℕ} (ha : 1 ≤ a) (hk : k < 4 * 3 ^ (a - 1)) :
    Reach a (3 * k) := by
  have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha
  rw [← ha_eq]
  rcases reach_or_sub_two (a - 1) k hk with h1 | ⟨hk2, h2⟩
  · simpa using reach_step h1 (Or.inl rfl)
  · have heq : 3 * k = 3 * (k - 2) + 6 := by omega
    rw [heq]
    exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))

private def CoversMultiplesOfThree (A : Finset ℕ) (M : ℕ) : Prop :=
  ∀ k ≤ M, ∃ s ⊆ A, ∑ x ∈ s, x = 3 * k

private lemma covers_scale_base {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d) :
    ∀ v ≤ 4 * 3 ^ (a - 1) - 1,
      ∃ t ⊆ (baseSet a).image (fun x => d * x), ∑ x ∈ t, x = 3 * (d * v) := by
  intro v hv
  have hv_lt : v < 4 * 3 ^ (a - 1) := by
    have : 0 < 3 ^ (a - 1) := pow_pos (by decide : 0 < 3) (a - 1)
    omega
  obtain ⟨s, hs_sub, hs_sum⟩ := reach_three_mul ha hv_lt
  refine ⟨s.image (fun x => d * x), image_subset_image hs_sub, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h),
    ← Finset.mul_sum, hs_sum]
  ring

private lemma covers_extend {A : Finset ℕ} {a m0 d : ℕ}
    (ha : 1 ≤ a) (hd : 0 < d)
    (hA : CoversMultiplesOfThree A m0)
    (hdisj : Disjoint A ((baseSet a).image (fun x => d * x)))
    (hoverlap : d ≤ m0 + 1) :
    CoversMultiplesOfThree (A ∪ (baseSet a).image (fun x => d * x))
      (m0 + d * (4 * 3 ^ (a - 1) - 1)) := by
  set k0 := 4 * 3 ^ (a - 1) - 1
  intro k hk
  by_cases hle : k ≤ d * k0
  · have hv_le : k / d ≤ k0 := Nat.div_le_of_le_mul hle
    have hu_le : k % d ≤ m0 := by
      have := Nat.mod_lt k hd
      omega
    have huv : k % d + d * (k / d) = k := by
      have := Nat.div_add_mod k d
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hA (k % d) hu_le
    obtain ⟨t, ht_sub, ht_sum⟩ := covers_scale_base ha hd (k / d) hv_le
    refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
    rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]
    omega
  · have hu_le : k - d * k0 ≤ m0 := by omega
    have huv : (k - d * k0) + d * k0 = k := by omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hA (k - d * k0) hu_le
    obtain ⟨t, ht_sub, ht_sum⟩ := covers_scale_base ha hd k0 (le_refl k0)
    refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
    rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]
    omega

private def GoodDiv (k0 D : ℕ) : Prop :=
  0 < D ∧ ¬ 3 ∣ D ∧ Even (D.factorization 5) ∧ ∀ p ∈ D.primeFactors, p ≠ 5 → p ≤ k0

private lemma covers_of_goodDiv_scaled {a c : ℕ} (ha : 1 ≤ a) (hc : 0 < c)
    (hk25 : 25 ≤ 4 * 3 ^ (a - 1) - 1)
    {A0 : Finset ℕ} {M0 : ℕ}
    (hA0_cov : CoversMultiplesOfThree A0 M0)
    (hA0_ndvd : ∀ z ∈ A0, ¬ c ∣ z)
    (hc_ov : c ≤ M0 + 1) :
    ∀ D, GoodDiv (4 * 3 ^ (a - 1) - 1) D →
      ∃ A : Finset ℕ, A0 ⊆ A ∧
        (∀ z ∈ A, z ∈ A0 ∨ (c ∣ z ∧ z ∣ 3 ^ a * 5 * (c * D))) ∧
        CoversMultiplesOfThree A (c * D * (4 * 3 ^ (a - 1) - 1)) := by
  set k0 := 4 * 3 ^ (a - 1) - 1
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro ⟨hD_pos, hD_not3, hD_ev5, hD_pf⟩
    by_cases hD1 : D = 1
    · subst hD1
      let B := (baseSet a).image (fun x => c * x)
      have hdisj : Disjoint A0 B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        simp only [B, mem_image] at hzB
        obtain ⟨x, _, rfl⟩ := hzB
        exact hA0_ndvd (c * x) hzA (dvd_mul_right c x)
      have hcov := covers_extend ha hc hA0_cov hdisj hc_ov
      refine ⟨A0 ∪ B, subset_union_left, ?_, ?_⟩
      · intro z hz
        rcases mem_union.mp hz with hzA | hzB
        · exact Or.inl hzA
        · right
          simp only [B, mem_image] at hzB
          obtain ⟨x, hx, rfl⟩ := hzB
          refine ⟨dvd_mul_right c x, ?_⟩
          have h1 := mem_baseSet_dvd hx
          rw [mul_one, mul_comm c x]
          exact Nat.mul_dvd_mul_right h1 c
      · intro k hk
        have hle : k ≤ M0 + c * k0 := by
          have : c * 1 * k0 = c * k0 := by ring
          rw [this] at hk
          exact le_trans hk (Nat.le_add_left _ _)
        exact hcov k hle
    · by_cases h5D : 5 ∣ D
      · have h5_pos : 0 < D.factorization 5 :=
          (by decide : Nat.Prime 5).factorization_pos_of_dvd hD_pos.ne' h5D
        obtain ⟨t, ht⟩ := hD_ev5
        have h5_ge2 : 2 ≤ D.factorization 5 := by omega
        have h25D : 25 ∣ D := (Nat.pow_dvd_pow 5 h5_ge2).trans (Nat.ordProj_dvd D 5)
        set D0 := D / 25
        have hD_eq : D = 25 * D0 := (Nat.mul_div_cancel' h25D).symm
        have hD0_pos : 0 < D0 := by omega
        have hD0_lt : D0 < D := by omega
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨25, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_ev5 : Even (D0.factorization 5) := by
          have hfac : D.factorization 5 = 2 + D0.factorization 5 := by
            rw [hD_eq, Nat.factorization_mul (by decide) hD0_pos.ne', Finsupp.add_apply]
            have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
            rw [h25, Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
          exact ⟨t - 1, by omega⟩
        have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ k0 := by
          intro p hp hp5
          apply hD_pf p _ hp5
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨25, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A1, hA0A1, hA1_prop, hA1_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
        let B := (baseSet a).image (fun x => (c * D) * x)
        have hdisj : Disjoint A1 B := by
          rw [Finset.disjoint_left]
          intro z hz1 hzB
          simp only [B, mem_image] at hzB
          obtain ⟨x, _, rfl⟩ := hzB
          rcases hA1_prop _ hz1 with hz0 | ⟨_, hzd⟩
          · exact hA0_ndvd _ hz0 ((dvd_mul_right c D).trans (dvd_mul_right (c * D) x))
          · have h1 : c * D ∣ 3 ^ a * 5 * (c * D0) := (dvd_mul_right (c * D) x).trans hzd
            rw [hD_eq] at h1
            have h2 : 25 ∣ 3 ^ a * 5 := by
              have hcd_pos : 0 < c * D0 := Nat.mul_pos hc hD0_pos
              have : (c * D0) * 25 ∣ (c * D0) * (3 ^ a * 5) := by
                have hl : (c * D0) * 25 = c * (25 * D0) := by ring
                have hr : (c * D0) * (3 ^ a * 5) = 3 ^ a * 5 * (c * D0) := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hcd_pos).mp this
            have h3 : 5 ∣ 3 ^ a := by
              have : 5 * 5 ∣ 5 * 3 ^ a := by simpa [mul_comm] using h2
              exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp this
            have h4 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3
            omega
        have hov : c * D ≤ c * D0 * k0 + 1 := by
          have h1 : 25 * (c * D0) ≤ k0 * (c * D0) := Nat.mul_le_mul_right _ hk25
          have h2 : c * D = 25 * (c * D0) := by rw [hD_eq]; ring
          have h3 : k0 * (c * D0) = c * D0 * k0 := by ring
          omega
        have hcov := covers_extend ha (Nat.mul_pos hc hD_pos) hA1_cov hdisj hov
        refine ⟨A1 ∪ B, hA0A1.trans subset_union_left, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hz1 | hzB
          · rcases hA1_prop z hz1 with hz0 | ⟨hcz, hzd⟩
            · exact Or.inl hz0
            · exact Or.inr ⟨hcz, hzd.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left c ⟨25, by rw [mul_comm]; exact hD_eq⟩))⟩
          · right
            simp only [B, mem_image] at hzB
            obtain ⟨x, hx, rfl⟩ := hzB
            refine ⟨(dvd_mul_right c D).trans (dvd_mul_right _ x), ?_⟩
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet_dvd hx) (c * D)
        · intro k hk
          exact hcov k (le_trans hk (Nat.le_add_left _ _))
      · obtain ⟨p, hp_pr, hpD⟩ := Nat.exists_prime_and_dvd hD1
        have hp_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpD, hD_pos.ne'⟩
        have hp5 : p ≠ 5 := fun h => h5D (h ▸ hpD)
        have hp3 : p ≠ 3 := fun h => hD_not3 (h ▸ hpD)
        have hp_le : p ≤ k0 := hD_pf p hp_mem hp5
        set D0 := D / p
        have hD_eq : D = p * D0 := (Nat.mul_div_cancel' hpD).symm
        have hD0_pos : 0 < D0 := by
          by_contra h0
          have : D0 = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero] at hD_eq
          omega
        have hD0_lt : D0 < D := by rw [hD_eq]; exact lt_mul_of_one_lt_left hD0_pos hp_pr.one_lt
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_not5 : ¬ 5 ∣ D0 := fun h => h5D (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_ev5 : Even (D0.factorization 5) := by
          rw [Nat.factorization_eq_zero_of_not_dvd hD0_not5]
          exact ⟨0, rfl⟩
        have hD0_pf : ∀ r ∈ D0.primeFactors, r ≠ 5 → r ≤ k0 := by
          intro r hr hr5
          apply hD_pf r _ hr5
          rw [Nat.mem_primeFactors] at hr ⊢
          exact ⟨hr.1, hr.2.1.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A1, hA0A1, hA1_prop, hA1_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
        let B := (baseSet a).image (fun x => (c * D) * x)
        have hdisj : Disjoint A1 B := by
          rw [Finset.disjoint_left]
          intro z hz1 hzB
          simp only [B, mem_image] at hzB
          obtain ⟨x, _, rfl⟩ := hzB
          rcases hA1_prop _ hz1 with hz0 | ⟨_, hzd⟩
          · exact hA0_ndvd _ hz0 ((dvd_mul_right c D).trans (dvd_mul_right (c * D) x))
          · have h1 : c * D ∣ 3 ^ a * 5 * (c * D0) := (dvd_mul_right (c * D) x).trans hzd
            rw [hD_eq] at h1
            have h2 : p ∣ 3 ^ a * 5 := by
              have hcd_pos : 0 < c * D0 := Nat.mul_pos hc hD0_pos
              have : (c * D0) * p ∣ (c * D0) * (3 ^ a * 5) := by
                have hl : (c * D0) * p = c * (p * D0) := by ring
                have hr : (c * D0) * (3 ^ a * 5) = 3 ^ a * 5 * (c * D0) := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hcd_pos).mp this
            rcases hp_pr.dvd_mul.mp h2 with h3a | h5p
            · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).mp (hp_pr.dvd_of_dvd_pow h3a))
            · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 5)).mp h5p)
        have hov : c * D ≤ c * D0 * k0 + 1 := by
          have h1 : p * (c * D0) ≤ k0 * (c * D0) := Nat.mul_le_mul_right _ hp_le
          have h2 : c * D = p * (c * D0) := by rw [hD_eq]; ring
          have h3 : k0 * (c * D0) = c * D0 * k0 := by ring
          omega
        have hcov := covers_extend ha (Nat.mul_pos hc hD_pos) hA1_cov hdisj hov
        refine ⟨A1 ∪ B, hA0A1.trans subset_union_left, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hz1 | hzB
          · rcases hA1_prop z hz1 with hz0 | ⟨hcz, hzd⟩
            · exact Or.inl hz0
            · exact Or.inr ⟨hcz, hzd.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left c ⟨p, by rw [mul_comm]; exact hD_eq⟩))⟩
          · right
            simp only [B, mem_image] at hzB
            obtain ⟨x, hx, rfl⟩ := hzB
            refine ⟨(dvd_mul_right c D).trans (dvd_mul_right _ x), ?_⟩
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet_dvd hx) (c * D)
        · intro k hk
          exact hcov k (le_trans hk (Nat.le_add_left _ _))

private lemma covers_of_goodDiv {a : ℕ} (ha : 1 ≤ a) (hk25 : 25 ≤ 4 * 3 ^ (a - 1) - 1)
    (D : ℕ) (hD : GoodDiv (4 * 3 ^ (a - 1) - 1) D) :
    ∃ A : Finset ℕ, (∀ z ∈ A, z ∣ 3 ^ a * 5 * D) ∧
      CoversMultiplesOfThree A (D * (4 * 3 ^ (a - 1) - 1)) := by
  have h0 : CoversMultiplesOfThree ∅ 0 := fun k hk => ⟨∅, empty_subset _, by simp; omega⟩
  obtain ⟨A, _, hA_prop, hA_cov⟩ :=
    covers_of_goodDiv_scaled ha (by decide : 0 < 1) hk25 h0 (fun z hz => by simp at hz) (by decide) D hD
  refine ⟨A, ?_, by simpa using hA_cov⟩
  intro z hz
  rcases hA_prop z hz with h0' | ⟨_, hzd⟩
  · simp at h0'
  · simpa using hzd

/- ### Branch 2A: Algebraic subset-sum covering via `baseSet2` for `excess ∉ {2, 22}` -/

private def baseSet2 (a : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i => 3 ^ i) ∪
  (range (a + 1)).image (fun i => 5 * 3 ^ i) ∪
  (range (a + 1)).image (fun i => 25 * 3 ^ i)

private lemma baseSet2_mono {a b : ℕ} (hab : a ≤ b) : baseSet2 a ⊆ baseSet2 b := by
  intro x hx
  simp only [baseSet2, mem_union, mem_image, mem_range] at hx ⊢
  rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
  · exact Or.inr ⟨i, by omega, rfl⟩

private lemma mem_baseSet2_dvd {a x : ℕ} (hx : x ∈ baseSet2 a) : x ∣ 3 ^ a * 25 := by
  simp only [baseSet2, mem_union, mem_image, mem_range] at hx
  rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact (Nat.pow_dvd_pow 3 (by omega : i ≤ a)).trans (dvd_mul_right _ _)
  · have h1 : 5 * 3 ^ i = 3 ^ i * 5 := by ring
    rw [h1]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) (by decide : 5 ∣ 25)
  · rw [mul_comm]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) 25

private def Reach2 (a k : ℕ) : Prop :=
  ∃ s ⊆ baseSet2 a, ∑ x ∈ s, x = k

private lemma reach2_step {a y d : ℕ} (hy : Reach2 a y)
    (hd : d = 0 ∨ d = 1 ∨ d = 5) : Reach2 (a + 1) (3 * y + d) := by
  obtain ⟨s, hs_sub, hs_sum⟩ := hy
  let s' : Finset ℕ := s.image (fun x => 3 * x)
  have hs'_sub : s' ⊆ baseSet2 (a + 1) := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxb := hs_sub hx
    simp only [baseSet2, mem_union, mem_image, mem_range] at hxb ⊢
    rcases hxb with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact Or.inl (Or.inl ⟨i + 1, by omega, by rw [pow_succ, mul_comm]⟩)
    · exact Or.inl (Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩)
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
  have hs'_sum : ∑ z ∈ s', z = 3 * y := by
    rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hs_sum]
  have hs'_dvd : ∀ z ∈ s', 3 ∣ z := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact dvd_mul_right 3 x
  have h1_mem : 1 ∈ baseSet2 (a + 1) := by
    simp only [baseSet2, mem_union, mem_image, mem_range]
    exact Or.inl (Or.inl ⟨0, by omega, by simp⟩)
  have h5_mem : 5 ∈ baseSet2 (a + 1) := by
    simp only [baseSet2, mem_union, mem_image, mem_range]
    exact Or.inl (Or.inr ⟨0, by omega, by simp⟩)
  have h1_not : 1 ∉ s' := fun h => by have := hs'_dvd 1 h; omega
  have h5_not : 5 ∉ s' := fun h => by have := hs'_dvd 5 h; omega
  rcases hd with rfl | rfl | rfl
  · exact ⟨s', hs'_sub, by omega⟩
  · refine ⟨insert 1 s', insert_subset h1_mem hs'_sub, ?_⟩
    rw [sum_insert h1_not, hs'_sum]; omega
  · refine ⟨insert 5 s', insert_subset h5_mem hs'_sub, ?_⟩
    rw [sum_insert h5_not, hs'_sum]; omega

private def base3List : List ℕ := [675, 225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1]

private def findSub2 : List ℕ → ℕ → Option (List ℕ)
  | [], 0 => some []
  | [], _ + 1 => none
  | x :: xs, k =>
    if x ≤ k then
      match findSub2 xs (k - x) with
      | some ys => some (x :: ys)
      | none => findSub2 xs k
    else findSub2 xs k

private lemma findSub2_sound :
    ∀ {xs : List ℕ} {k : ℕ} {ys : List ℕ},
      findSub2 xs k = some ys → ys.Sublist xs ∧ ys.sum = k
  | [], 0, ys, h => by
    simp [findSub2] at h
    subst h
    exact ⟨List.Sublist.slnil, rfl⟩
  | [], k + 1, ys, h => by simp [findSub2] at h
  | x :: xs, k, ys, h => by
    simp only [findSub2] at h
    split_ifs at h with hle
    · cases hm : findSub2 xs (k - x) with
      | some zs =>
        rw [hm] at h
        injection h with hy
        subst hy
        obtain ⟨hsub, hsum⟩ := findSub2_sound hm
        exact ⟨hsub.cons_cons x, by simp [hsum]; omega⟩
      | none =>
        rw [hm] at h
        obtain ⟨hsub, hsum⟩ := findSub2_sound h
        exact ⟨hsub.cons x, hsum⟩
    · obtain ⟨hsub, hsum⟩ := findSub2_sound h
      exact ⟨hsub.cons x, hsum⟩

private def checkBase3All : Bool :=
  (List.range 541).all (fun k =>
    k == 2 || k == 7 || k == 11 || k == 22 || (findSub2 base3List k).isSome)

private theorem checkBase3All_ok : checkBase3All = true := by decide +kernel

private lemma base3List_nodup : base3List.Nodup := by decide

private lemma base3List_mem_baseSet2 : ∀ x ∈ base3List, x ∈ baseSet2 3 := by
  intro x hx
  simp only [base3List, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [baseSet2, mem_union, mem_image, mem_range]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨3, by decide, by norm_num⟩
  · exact Or.inr ⟨2, by decide, by norm_num⟩
  · exact Or.inl (Or.inr ⟨3, by decide, by norm_num⟩)
  · exact Or.inr ⟨1, by decide, by norm_num⟩
  · exact Or.inl (Or.inr ⟨2, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨3, by decide, by norm_num⟩)
  · exact Or.inr ⟨0, by decide, by norm_num⟩
  · exact Or.inl (Or.inr ⟨1, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨2, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨0, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨1, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨0, by decide, by norm_num⟩)

private lemma reach2_base3 {k : ℕ} (hk : k ≤ 540)
    (h2 : k ≠ 2) (h7 : k ≠ 7) (h11 : k ≠ 11) (h22 : k ≠ 22) : Reach2 3 k := by
  have hall := List.all_eq_true.mp checkBase3All_ok k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hall
  have hex : ∃ ys, findSub2 base3List k = some ys := by
    rcases hall with (((rfl | rfl) | rfl) | rfl) | hex
    · exact (h2 rfl).elim
    · exact (h7 rfl).elim
    · exact (h11 rfl).elim
    · exact (h22 rfl).elim
    · exact hex
  obtain ⟨ys, hys⟩ := hex
  obtain ⟨hsub, hsum⟩ := findSub2_sound hys
  refine ⟨ys.toFinset, ?_, ?_⟩
  · intro x hx
    exact base3List_mem_baseSet2 x (hsub.subset (List.mem_toFinset.mp hx))
  · rw [List.sum_toFinset _ (base3List_nodup.sublist hsub)]
    simpa using hsum

private lemma reach2_interval : ∀ a, 3 ≤ a → ∀ k, 23 ≤ k → k ≤ 20 * 3 ^ a → Reach2 a k
  | 0, ha, _, _, _ => by omega
  | 1, ha, _, _, _ => by omega
  | 2, ha, _, _, _ => by omega
  | 3, _, k, hlo, hhi =>
    reach2_base3 (by simpa using hhi) (by omega) (by omega) (by omega) (by omega)
  | a + 4, _, k, hlo, hhi => by
    by_cases hle : k ≤ 20 * 3 ^ (a + 3)
    · obtain ⟨s, hs_sub, hs_sum⟩ := reach2_interval (a + 3) (by omega) k hlo hle
      exact ⟨s, hs_sub.trans (baseSet2_mono (by omega)), hs_sum⟩
    · have hge540 : 540 ≤ 20 * 3 ^ (a + 3) := by
        have h3 : 27 ≤ 3 ^ (a + 3) := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk75 : 75 ≤ k := by omega
      have hmul3 : 20 * 3 ^ (a + 4) = 3 * (20 * 3 ^ (a + 3)) := by rw [pow_succ]; ring
      have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hr : k % 3
      · have hq_lo : 23 ≤ k / 3 := by omega
        have hq_hi : k / 3 ≤ 20 * 3 ^ (a + 3) := by omega
        have hrec := reach2_interval (a + 3) (by omega) (k / 3) hq_lo hq_hi
        have heq : k = 3 * (k / 3) + 0 := by omega
        rw [heq]
        exact reach2_step hrec (Or.inl rfl)
      · have hq_lo : 23 ≤ k / 3 := by omega
        have hq_hi : k / 3 ≤ 20 * 3 ^ (a + 3) := by omega
        have hrec := reach2_interval (a + 3) (by omega) (k / 3) hq_lo hq_hi
        have heq : k = 3 * (k / 3) + 1 := by omega
        rw [heq]
        exact reach2_step hrec (Or.inr (Or.inl rfl))
      · have hq_lo : 23 ≤ (k - 5) / 3 := by omega
        have hq_hi : (k - 5) / 3 ≤ 20 * 3 ^ (a + 3) := by omega
        have hrec := reach2_interval (a + 3) (by omega) ((k - 5) / 3) hq_lo hq_hi
        have heq : k = 3 * ((k - 5) / 3) + 5 := by omega
        rw [heq]
        exact reach2_step hrec (Or.inr (Or.inr rfl))

private def CoversInterval (A : Finset ℕ) (L R : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ R → ∃ s ⊆ A, ∑ y ∈ s, y = x

private lemma covers2_scale_base {a d : ℕ} (ha : 3 ≤ a) (hd : 0 < d) :
    ∀ v, 23 ≤ v → v ≤ 20 * 3 ^ a →
      ∃ t ⊆ (baseSet2 a).image (fun x => d * x), ∑ y ∈ t, y = d * v := by
  intro v hlo hhi
  obtain ⟨s, hs_sub, hs_sum⟩ := reach2_interval a ha v hlo hhi
  refine ⟨s.image (fun x => d * x), image_subset_image hs_sub, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h),
    ← Finset.mul_sum, hs_sum]

private lemma covers2_extend {A : Finset ℕ} {a m0 d : ℕ}
    (ha : 3 ≤ a) (hd : 0 < d)
    (hA : CoversInterval A 23 m0)
    (hdisj : Disjoint A ((baseSet2 a).image (fun x => d * x)))
    (hoverlap : 23 * d + 23 ≤ m0) :
    CoversInterval (A ∪ (baseSet2 a).image (fun x => d * x)) 23 (m0 + d * (20 * 3 ^ a)) := by
  set U := 20 * 3 ^ a
  have hU23 : 23 ≤ U := by
    have : 27 ≤ 3 ^ a := calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  intro x hx_lo hx_hi
  by_cases h1 : x ≤ m0
  · obtain ⟨s, hs_sub, hs_sum⟩ := hA x hx_lo h1
    exact ⟨s, hs_sub.trans subset_union_left, hs_sum⟩
  · by_cases h2 : x ≤ d * U + 23
    · set z := (x - 23) / d
      set y := 23 + (x - 23) % d
      have hy_lo : 23 ≤ y := by omega
      have hy_hi : y ≤ m0 := by
        have hmod := Nat.mod_lt (x - 23) hd
        omega
      have hz_lo : 23 ≤ z := by
        have : 23 * d ≤ x - 23 := by omega
        exact (Nat.le_div_iff_mul_le hd).mpr this
      have hz_hi : z ≤ U := by
        have : x - 23 ≤ d * U := by omega
        exact Nat.div_le_of_le_mul this
      have hyz : y + d * z = x := by
        dsimp [y, z]
        have := Nat.div_add_mod (x - 23) d
        omega
      obtain ⟨s, hs_sub, hs_sum⟩ := hA y hy_lo hy_hi
      obtain ⟨t, ht_sub, ht_sum⟩ := covers2_scale_base ha hd z hz_lo hz_hi
      refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
      rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum, hyz]
    · set y := x - d * U
      have hy_lo : 23 ≤ y := by omega
      have hy_hi : y ≤ m0 := by omega
      obtain ⟨s, hs_sub, hs_sum⟩ := hA y hy_lo hy_hi
      obtain ⟨t, ht_sub, ht_sum⟩ := covers2_scale_base ha hd U hU23 (le_refl U)
      refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
      rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]
      omega

private def GoodDiv2 (B D : ℕ) : Prop :=
  0 < D ∧ ¬ 3 ∣ D ∧ 3 ∣ D.factorization 5 ∧ ∀ p ∈ D.primeFactors, p ≠ 5 → p ≤ B

private lemma covers2_of_goodDiv2_scaled {a B c : ℕ} (ha : 3 ≤ a) (hc : 0 < c)
    (hB125 : 125 ≤ B) (hBU : 23 * B + 23 ≤ 20 * 3 ^ a)
    {A0 : Finset ℕ} {M0 : ℕ}
    (hA0_cov : CoversInterval A0 23 M0)
    (hA0_ndvd : ∀ z ∈ A0, ¬ c ∣ z)
    (hc_ov : 23 * c + 23 ≤ M0) :
    ∀ D, GoodDiv2 B D →
      ∃ A : Finset ℕ, A0 ⊆ A ∧
        (∀ z ∈ A, z ∈ A0 ∨ (c ∣ z ∧ z ∣ 3 ^ a * 25 * (c * D))) ∧
        CoversInterval A 23 (c * D * (20 * 3 ^ a)) := by
  set U := 20 * 3 ^ a
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro ⟨hD_pos, hD_not3, hD_3v5, hD_pf⟩
    by_cases hD1 : D = 1
    · subst hD1
      let S := (baseSet2 a).image (fun x => c * x)
      have hdisj : Disjoint A0 S := by
        rw [Finset.disjoint_left]
        intro z hzA hzS
        simp only [S, mem_image] at hzS
        obtain ⟨x, _, rfl⟩ := hzS
        exact hA0_ndvd (c * x) hzA (dvd_mul_right c x)
      have hcov := covers2_extend ha hc hA0_cov hdisj hc_ov
      refine ⟨A0 ∪ S, subset_union_left, ?_, ?_⟩
      · intro z hz
        rcases mem_union.mp hz with hzA | hzS
        · exact Or.inl hzA
        · right
          simp only [S, mem_image] at hzS
          obtain ⟨x, hx, rfl⟩ := hzS
          refine ⟨dvd_mul_right c x, ?_⟩
          rw [mul_one, mul_comm c x]
          exact Nat.mul_dvd_mul_right (mem_baseSet2_dvd hx) c
      · intro x hx_lo hx_hi
        have hle : x ≤ M0 + c * U := by
          have : c * 1 * U = c * U := by ring
          rw [this] at hx_hi
          exact le_trans hx_hi (Nat.le_add_left _ _)
        exact hcov x hx_lo hle
    · by_cases h5D : 5 ∣ D
      · have h5_pos : 0 < D.factorization 5 :=
          (by decide : Nat.Prime 5).factorization_pos_of_dvd hD_pos.ne' h5D
        obtain ⟨t, ht⟩ := hD_3v5
        have h5_ge3 : 3 ≤ D.factorization 5 := by omega
        have h125D : 125 ∣ D := by
          have : 125 = 5 ^ 3 := by norm_num
          rw [this]
          exact (Nat.pow_dvd_pow 5 h5_ge3).trans (Nat.ordProj_dvd D 5)
        set D0 := D / 125
        have hD_eq : D = 125 * D0 := (Nat.mul_div_cancel' h125D).symm
        have hD0_pos : 0 < D0 := by omega
        have hD0_lt : D0 < D := by omega
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨125, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_3v5 : 3 ∣ D0.factorization 5 := by
          have hfac : D.factorization 5 = 3 + D0.factorization 5 := by
            rw [hD_eq, Nat.factorization_mul (by decide) hD0_pos.ne', Finsupp.add_apply]
            have h125 : (125 : ℕ) = 5 ^ 3 := by norm_num
            rw [h125, Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
          exact ⟨t - 1, by omega⟩
        have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ B := by
          intro p hp hp5
          apply hD_pf p _ hp5
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨125, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A1, hA0A1, hA1_prop, hA1_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_3v5, hD0_pf⟩
        let S := (baseSet2 a).image (fun x => (c * D) * x)
        have hdisj : Disjoint A1 S := by
          rw [Finset.disjoint_left]
          intro z hz1 hzS
          simp only [S, mem_image] at hzS
          obtain ⟨x, _, rfl⟩ := hzS
          rcases hA1_prop _ hz1 with hz0 | ⟨_, hzd⟩
          · exact hA0_ndvd _ hz0 ((dvd_mul_right c D).trans (dvd_mul_right (c * D) x))
          · have h1 : c * D ∣ 3 ^ a * 25 * (c * D0) := (dvd_mul_right (c * D) x).trans hzd
            rw [hD_eq] at h1
            have h2 : 125 ∣ 3 ^ a * 25 := by
              have hcd_pos : 0 < c * D0 := Nat.mul_pos hc hD0_pos
              have : (c * D0) * 125 ∣ (c * D0) * (3 ^ a * 25) := by
                have hl : (c * D0) * 125 = c * (125 * D0) := by ring
                have hr : (c * D0) * (3 ^ a * 25) = 3 ^ a * 25 * (c * D0) := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hcd_pos).mp this
            have h3 : 5 ∣ 3 ^ a := by
              have : 25 * 5 ∣ 25 * 3 ^ a := by simpa [mul_comm] using h2
              exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 25)).mp this
            have h4 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3
            omega
        have hov : 23 * (c * D) + 23 ≤ c * D0 * U := by
          have h1 : 23 * 125 + 23 ≤ U := by omega
          have hcd_pos : 1 ≤ c * D0 := Nat.mul_pos hc hD0_pos
          have h2 : (c * D0) * (23 * 125 + 23) ≤ (c * D0) * U := Nat.mul_le_mul_left _ h1
          have h3 : 23 * (c * (125 * D0)) + 23 ≤ (c * D0) * (23 * 125 + 23) := by
            have : (c * D0) * (23 * 125 + 23) = 23 * (c * (125 * D0)) + 23 * (c * D0) := by ring
            omega
          rw [hD_eq]
          exact h3.trans h2
        have hcov := covers2_extend ha (Nat.mul_pos hc hD_pos) hA1_cov hdisj hov
        refine ⟨A1 ∪ S, hA0A1.trans subset_union_left, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hz1 | hzS
          · rcases hA1_prop z hz1 with hz0 | ⟨hcz, hzd⟩
            · exact Or.inl hz0
            · exact Or.inr ⟨hcz, hzd.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left c ⟨125, by rw [mul_comm]; exact hD_eq⟩))⟩
          · right
            simp only [S, mem_image] at hzS
            obtain ⟨x, hx, rfl⟩ := hzS
            refine ⟨(dvd_mul_right c D).trans (dvd_mul_right _ x), ?_⟩
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet2_dvd hx) (c * D)
        · intro x hx_lo hx_hi
          exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))
      · obtain ⟨p, hp_pr, hpD⟩ := Nat.exists_prime_and_dvd hD1
        have hp_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpD, hD_pos.ne'⟩
        have hp5 : p ≠ 5 := fun h => h5D (h ▸ hpD)
        have hp3 : p ≠ 3 := fun h => hD_not3 (h ▸ hpD)
        have hp_le : p ≤ B := hD_pf p hp_mem hp5
        set D0 := D / p
        have hD_eq : D = p * D0 := (Nat.mul_div_cancel' hpD).symm
        have hD0_pos : 0 < D0 := by
          by_contra h0
          have : D0 = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero] at hD_eq
          omega
        have hD0_lt : D0 < D := by rw [hD_eq]; exact lt_mul_of_one_lt_left hD0_pos hp_pr.one_lt
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_not5 : ¬ 5 ∣ D0 := fun h => h5D (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_3v5 : 3 ∣ D0.factorization 5 := by
          rw [Nat.factorization_eq_zero_of_not_dvd hD0_not5]
          exact dvd_zero 3
        have hD0_pf : ∀ r ∈ D0.primeFactors, r ≠ 5 → r ≤ B := by
          intro r hr hr5
          apply hD_pf r _ hr5
          rw [Nat.mem_primeFactors] at hr ⊢
          exact ⟨hr.1, hr.2.1.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A1, hA0A1, hA1_prop, hA1_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_3v5, hD0_pf⟩
        let S := (baseSet2 a).image (fun x => (c * D) * x)
        have hdisj : Disjoint A1 S := by
          rw [Finset.disjoint_left]
          intro z hz1 hzS
          simp only [S, mem_image] at hzS
          obtain ⟨x, _, rfl⟩ := hzS
          rcases hA1_prop _ hz1 with hz0 | ⟨_, hzd⟩
          · exact hA0_ndvd _ hz0 ((dvd_mul_right c D).trans (dvd_mul_right (c * D) x))
          · have h1 : c * D ∣ 3 ^ a * 25 * (c * D0) := (dvd_mul_right (c * D) x).trans hzd
            rw [hD_eq] at h1
            have h2 : p ∣ 3 ^ a * 25 := by
              have hcd_pos : 0 < c * D0 := Nat.mul_pos hc hD0_pos
              have : (c * D0) * p ∣ (c * D0) * (3 ^ a * 25) := by
                have hl : (c * D0) * p = c * (p * D0) := by ring
                have hr : (c * D0) * (3 ^ a * 25) = 3 ^ a * 25 * (c * D0) := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hcd_pos).mp this
            rcases hp_pr.dvd_mul.mp h2 with h3a | h25p
            · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).mp (hp_pr.dvd_of_dvd_pow h3a))
            · have h5p : p ∣ 5 := hp_pr.dvd_of_dvd_pow (show p ∣ 5 ^ 2 by simpa using h25p)
              exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 5)).mp h5p)
        have hov : 23 * (c * D) + 23 ≤ c * D0 * U := by
          have h1 : 23 * p + 23 ≤ U := by omega
          have hcd_pos : 1 ≤ c * D0 := Nat.mul_pos hc hD0_pos
          have h2 : (c * D0) * (23 * p + 23) ≤ (c * D0) * U := Nat.mul_le_mul_left _ h1
          have h3 : 23 * (c * (p * D0)) + 23 ≤ (c * D0) * (23 * p + 23) := by
            have : (c * D0) * (23 * p + 23) = 23 * (c * (p * D0)) + 23 * (c * D0) := by ring
            omega
          rw [hD_eq]
          exact h3.trans h2
        have hcov := covers2_extend ha (Nat.mul_pos hc hD_pos) hA1_cov hdisj hov
        refine ⟨A1 ∪ S, hA0A1.trans subset_union_left, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hz1 | hzS
          · rcases hA1_prop z hz1 with hz0 | ⟨hcz, hzd⟩
            · exact Or.inl hz0
            · exact Or.inr ⟨hcz, hzd.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left c ⟨p, by rw [mul_comm]; exact hD_eq⟩))⟩
          · right
            simp only [S, mem_image] at hzS
            obtain ⟨x, hx, rfl⟩ := hzS
            refine ⟨(dvd_mul_right c D).trans (dvd_mul_right _ x), ?_⟩
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet2_dvd hx) (c * D)
        · intro x hx_lo hx_hi
          exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))

private lemma covers2_of_goodDiv2 {a B : ℕ} (ha : 3 ≤ a)
    (hB125 : 125 ≤ B) (hBU : 23 * B + 23 ≤ 20 * 3 ^ a) :
    ∀ D, GoodDiv2 B D →
      ∃ A : Finset ℕ, (∀ z ∈ A, z ∣ 3 ^ a * 25 * D) ∧
        CoversInterval A 23 (D * (20 * 3 ^ a)) := by
  set U := 20 * 3 ^ a
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro ⟨hD_pos, hD_not3, hD_3v5, hD_pf⟩
    by_cases hD1 : D = 1
    · subst hD1
      refine ⟨baseSet2 a, ?_, ?_⟩
      · intro z hz; simpa using mem_baseSet2_dvd hz
      · intro x hx_lo hx_hi
        exact reach2_interval a ha x hx_lo (by simpa using hx_hi)
    · by_cases h5D : 5 ∣ D
      · have h5_pos : 0 < D.factorization 5 :=
          (by decide : Nat.Prime 5).factorization_pos_of_dvd hD_pos.ne' h5D
        obtain ⟨t, ht⟩ := hD_3v5
        have h5_ge3 : 3 ≤ D.factorization 5 := by omega
        have h125D : 125 ∣ D := by
          have : 125 = 5 ^ 3 := by norm_num
          rw [this]
          exact (Nat.pow_dvd_pow 5 h5_ge3).trans (Nat.ordProj_dvd D 5)
        set D0 := D / 125
        have hD_eq : D = 125 * D0 := (Nat.mul_div_cancel' h125D).symm
        have hD0_pos : 0 < D0 := by omega
        have hD0_lt : D0 < D := by omega
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨125, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_3v5 : 3 ∣ D0.factorization 5 := by
          have hfac : D.factorization 5 = 3 + D0.factorization 5 := by
            rw [hD_eq, Nat.factorization_mul (by decide) hD0_pos.ne', Finsupp.add_apply]
            have h125 : (125 : ℕ) = 5 ^ 3 := by norm_num
            rw [h125, Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
          exact ⟨t - 1, by omega⟩
        have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ B := by
          intro p hp hp5
          apply hD_pf p _ hp5
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨125, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_3v5, hD0_pf⟩
        let S := (baseSet2 a).image (fun x => D * x)
        have hdisj : Disjoint A0 S := by
          rw [Finset.disjoint_left]
          intro z hzA hzS
          simp only [S, mem_image] at hzS
          obtain ⟨x, _, rfl⟩ := hzS
          have h1 : D ∣ 3 ^ a * 25 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
          rw [hD_eq] at h1
          have h2 : 125 ∣ 3 ^ a * 25 := by
            have : D0 * 125 ∣ D0 * (3 ^ a * 25) := by
              have hl : D0 * 125 = 125 * D0 := by ring
              have hr : D0 * (3 ^ a * 25) = 3 ^ a * 25 * D0 := by ring
              rwa [hl, hr]
            exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
          have h3 : 5 ∣ 3 ^ a := by
            have : 25 * 5 ∣ 25 * 3 ^ a := by simpa [mul_comm] using h2
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 25)).mp this
          have h4 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3
          omega
        have hov : 23 * D + 23 ≤ D0 * U := by
          have h1 : 23 * 125 + 23 ≤ U := by omega
          have h2 : D0 * (23 * 125 + 23) ≤ D0 * U := Nat.mul_le_mul_left D0 h1
          have h3 : 23 * (125 * D0) + 23 ≤ D0 * (23 * 125 + 23) := by
            have : D0 * (23 * 125 + 23) = 23 * (125 * D0) + 23 * D0 := by ring
            omega
          rw [hD_eq]
          exact h3.trans h2
        have hcov := covers2_extend ha hD_pos hA0_cov hdisj hov
        refine ⟨A0 ∪ S, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hzA | hzS
          · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨125, by rw [mul_comm]; exact hD_eq⟩)
          · simp only [S, mem_image] at hzS
            obtain ⟨x, hx, rfl⟩ := hzS
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet2_dvd hx) D
        · intro x hx_lo hx_hi
          exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))
      · obtain ⟨p, hp_pr, hpD⟩ := Nat.exists_prime_and_dvd hD1
        have hp_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpD, hD_pos.ne'⟩
        have hp5 : p ≠ 5 := fun h => h5D (h ▸ hpD)
        have hp3 : p ≠ 3 := fun h => hD_not3 (h ▸ hpD)
        have hp_le : p ≤ B := hD_pf p hp_mem hp5
        set D0 := D / p
        have hD_eq : D = p * D0 := (Nat.mul_div_cancel' hpD).symm
        have hD0_pos : 0 < D0 := by
          by_contra h0
          have : D0 = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero] at hD_eq
          omega
        have hD0_lt : D0 < D := by rw [hD_eq]; exact lt_mul_of_one_lt_left hD0_pos hp_pr.one_lt
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_not5 : ¬ 5 ∣ D0 := fun h => h5D (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_3v5 : 3 ∣ D0.factorization 5 := by
          rw [Nat.factorization_eq_zero_of_not_dvd hD0_not5]
          exact dvd_zero 3
        have hD0_pf : ∀ r ∈ D0.primeFactors, r ≠ 5 → r ≤ B := by
          intro r hr hr5
          apply hD_pf r _ hr5
          rw [Nat.mem_primeFactors] at hr ⊢
          exact ⟨hr.1, hr.2.1.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_3v5, hD0_pf⟩
        let S := (baseSet2 a).image (fun x => D * x)
        have hdisj : Disjoint A0 S := by
          rw [Finset.disjoint_left]
          intro z hzA hzS
          simp only [S, mem_image] at hzS
          obtain ⟨x, _, rfl⟩ := hzS
          have h1 : D ∣ 3 ^ a * 25 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
          rw [hD_eq] at h1
          have h2 : p ∣ 3 ^ a * 25 := by
            have : D0 * p ∣ D0 * (3 ^ a * 25) := by
              have hl : D0 * p = p * D0 := by ring
              have hr : D0 * (3 ^ a * 25) = 3 ^ a * 25 * D0 := by ring
              rwa [hl, hr]
            exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
          rcases hp_pr.dvd_mul.mp h2 with h3a | h25p
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).mp (hp_pr.dvd_of_dvd_pow h3a))
          · have h5p : p ∣ 5 := hp_pr.dvd_of_dvd_pow (show p ∣ 5 ^ 2 by simpa using h25p)
            exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 5)).mp h5p)
        have hov : 23 * D + 23 ≤ D0 * U := by
          have h1 : 23 * p + 23 ≤ U := by omega
          have h2 : D0 * (23 * p + 23) ≤ D0 * U := Nat.mul_le_mul_left D0 h1
          have h3 : 23 * (p * D0) + 23 ≤ D0 * (23 * p + 23) := by
            have : D0 * (23 * p + 23) = 23 * (p * D0) + 23 * D0 := by ring
            omega
          rw [hD_eq]
          exact h3.trans h2
        have hcov := covers2_extend ha hD_pos hA0_cov hdisj hov
        refine ⟨A0 ∪ S, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hzA | hzS
          · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨p, by rw [mul_comm]; exact hD_eq⟩)
          · simp only [S, mem_image] at hzS
            obtain ⟨x, hx, rfl⟩ := hzS
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right (mem_baseSet2_dvd hx) D
        · intro x hx_lo hx_hi
          exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))

/- ### Branch 2B: AM-GM tail bound + 4084-node certified kernel check ruling out `excess ∈ {2, 22}` -/

private lemma one_add_sum_le_prod_one_add :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 1 + l.sum ≤ (l.map (fun x => 1 + x)).prod
  | [], _ => by simp
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := one_add_sum_le_prod_one_add xs hxs
    have hsum : 0 ≤ xs.sum := List.sum_nonneg hxs
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith

private lemma one_add_inv_prod_le_sig_div_prod :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) →
      (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod ≤ (listSig xs : ℝ) / (listProd xs : ℝ)
  | [], _ => by simp [listSig, listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have hxs : ∀ y ∈ xs, 0 < y.1 ∧ 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := one_add_inv_prod_le_sig_div_prod xs hxs
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpeR : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp e)
    have hstep : (1 : ℝ) + 1 / (p : ℝ) ≤ (sigPow p e : ℝ) / (p ^ e : ℕ) := by
      have hnat : p ^ e + p ^ (e - 1) ≤ sigPow p e := by
        have := sigPow_ge_two_terms (p := p) (e := e) he; omega
      have hmul : p ^ e * p + p ^ e ≤ sigPow p e * p := by
        have hpe_eq : p ^ (e - 1) * p = p ^ e := by
          rw [← pow_succ, Nat.sub_add_cancel he]
        calc p ^ e * p + p ^ e = (p ^ e + p ^ (e - 1)) * p := by rw [add_mul, hpe_eq]
          _ ≤ sigPow p e * p := Nat.mul_le_mul_right p hnat
      have hmulR : ((p ^ e : ℕ) : ℝ) * (p : ℝ) + ((p ^ e : ℕ) : ℝ) ≤ (sigPow p e : ℝ) * (p : ℝ) := by
        exact_mod_cast hmul
      rw [one_add_div hpR.ne', div_le_div_iff₀ hpR hpeR]
      linarith
    have hnonneg : 0 ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := by
      apply List.prod_nonneg
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      positivity
    simp only [List.map_cons, List.prod_cons, listSig, listProd, Nat.cast_mul]
    rw [mul_div_mul_comm]
    exact mul_le_mul hstep ih hnonneg (by positivity)

private lemma list_prod_le_listProd :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) →
      (xs.map (fun x => x.1)).prod ≤ listProd xs
  | [], _ => by simp [listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have ih := list_prod_le_listProd xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, listProd]
    exact Nat.mul_le_mul (Nat.le_self_pow he.ne' p) ih

private lemma listProd_le_listSig :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → listProd xs ≤ listSig xs
  | [], _ => by simp [listProd, listSig]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have h1 := sigPow_ge_two_terms (p := p) (e := e) he
    have ih := listProd_le_listSig xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [listProd, listSig]
    exact Nat.mul_le_mul (by omega) ih

private lemma listProd_pos_of_pos :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → 0 < listProd xs
  | [], _ => by simp [listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, _⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp e) (listProd_pos_of_pos xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma listProd_lt_listSig :
    ∀ {xs : List (ℕ × ℕ)}, xs ≠ [] → (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → listProd xs < listSig xs
  | [], hne, _ => (hne rfl).elim
  | (p, e) :: xs, _, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have hxs : ∀ y ∈ xs, 0 < y.1 ∧ 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hpe_lt : p ^ e < sigPow p e := by
      have h1 := sigPow_ge_two_terms (p := p) (e := e) he
      have h2 := pow_pos hp (e - 1)
      omega
    have hrest : listProd xs ≤ listSig xs := listProd_le_listSig xs hxs
    have hpos : 0 < listProd xs := listProd_pos_of_pos xs hxs
    simp only [listProd, listSig]
    calc p ^ e * listProd xs < sigPow p e * listProd xs := Nat.mul_lt_mul_of_pos_right hpe_lt hpos
      _ ≤ sigPow p e * listSig xs := Nat.mul_le_mul_left _ hrest

private lemma list_prod_inv_eq :
    ∀ (xs : List (ℕ × ℕ)),
      (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod = 1 / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [list_prod_inv_eq xs]
    ring

private lemma amgm_tail_bound {curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hprev : SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs))
    (hmax : curM * listProd xs ≤ MAX_M) :
    SIG3_PREV * curSig < 2 * P3_PREV * curM ∧
    curM * (xs.length * (SIG3_PREV * curSig)) ^ xs.length <
      (2 * P3_PREV * curM - SIG3_PREV * curSig) ^ xs.length * MAX_M := by
  have hP_pos : 0 < listProd xs := listProd_pos_of_pos xs hpos
  have hPS_lt : listProd xs < listSig xs := listProd_lt_listSig hne hpos
  set L := SIG3_PREV * curSig
  set R := 2 * P3_PREV * curM
  have hL_pos : 0 < L := Nat.mul_pos (by norm_num [SIG3_PREV]) hcurSig
  have hL_lt_R : L < R := by
    have h1 : L * listProd xs < L * listSig xs := Nat.mul_lt_mul_of_pos_left hPS_lt hL_pos
    have h2 : L * listSig xs < R * listProd xs := by
      calc L * listSig xs = SIG3_PREV * (curSig * listSig xs) := by dsimp [L]; ring
        _ < 2 * P3_PREV * (curM * listProd xs) := hprev
        _ = R * listProd xs := by dsimp [R]; ring
    exact Nat.lt_of_mul_lt_mul_right (h1.trans h2)
  refine ⟨hL_lt_R, ?_⟩
  set k := xs.length
  have hk_pos : 0 < k := List.length_pos_iff.mpr hne
  set d := R - L
  have hd_pos : 0 < d := by omega
  have hsum_lt : (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < (d : ℝ) / (L : ℝ) := by
    have h1 := one_add_sum_le_prod_one_add (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))) (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      positivity)
    rw [List.map_map] at h1
    have h2 := one_add_inv_prod_le_sig_div_prod xs hpos
    have h3 : (listSig xs : ℝ) / (listProd xs : ℝ) < (R : ℝ) / (L : ℝ) := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hP_pos) (Nat.cast_pos.mpr hL_pos)]
      have hnat : listSig xs * L < R * listProd xs := by
        calc listSig xs * L = SIG3_PREV * (curSig * listSig xs) := by dsimp [L]; ring
          _ < 2 * P3_PREV * (curM * listProd xs) := hprev
          _ = R * listProd xs := by dsimp [R]; ring
      exact_mod_cast hnat
    have hR_eq : (R : ℝ) = (L : ℝ) + (d : ℝ) := by exact_mod_cast (by omega : R = L + d)
    have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
    have hRL : (R : ℝ) / (L : ℝ) = 1 + (d : ℝ) / (L : ℝ) := by
      rw [hR_eq, add_div, div_self hL_ne]
    have hchain : 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < 1 + (d : ℝ) / (L : ℝ) := by
      calc 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum
          ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := h1
        _ ≤ (listSig xs : ℝ) / (listProd xs : ℝ) := h2
        _ < (R : ℝ) / (L : ℝ) := h3
        _ = 1 + (d : ℝ) / (L : ℝ) := hRL
    linarith
  let f : Fin k → ℝ := fun i => (1 : ℝ) / ((xs.get i).1 : ℝ)
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ f i := fun i _ => by
    dsimp [f]; positivity
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ ((1 : ℝ) / (k : ℝ)) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), ((1 : ℝ) / (k : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr hk_pos).ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (k : ℝ)) f hw_nn hw_sum hf_nn
  have hsum_fin : ∑ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp [k]) (fun i h1 h2 => by simp [f])
  have hprod_fin : ∏ i : Fin k, f i = (1 : ℝ) / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ) := by
    have h1 : ∏ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod := by
      rw [← List.prod_ofFn]
      congr 1
      exact List.ext_get (by simp [k]) (fun i h1 h2 => by simp [f])
    rw [h1, list_prod_inv_eq]
  have hgm_pow : (∏ i : Fin k, f i ^ ((1 : ℝ) / (k : ℝ))) ^ k = ∏ i : Fin k, f i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn i (Finset.mem_univ i))]
    have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := div_mul_cancel₀ 1 (Nat.cast_pos.mpr hk_pos).ne'
    rw [this, Real.rpow_one]
  have ham_lt : ∑ i : Fin k, (1 : ℝ) / (k : ℝ) * f i < (d : ℝ) / ((k : ℝ) * (L : ℝ)) := by
    rw [← Finset.mul_sum, hsum_fin]
    calc (1 : ℝ) / (k : ℝ) * (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum
        < (1 : ℝ) / (k : ℝ) * ((d : ℝ) / (L : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (d : ℝ) / ((k : ℝ) * (L : ℝ)) := by ring
  have hlt_pow : ∏ i : Fin k, f i < ((d : ℝ) / ((k : ℝ) * (L : ℝ))) ^ k := by
    rw [← hgm_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hamgm ham_lt)
      (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf_nn i (Finset.mem_univ i)) _)) hk_pos.ne'
  rw [hprod_fin, div_pow] at hlt_pow
  have hprod_pos : 0 < (xs.map (fun x => x.1)).prod := by
    apply List.prod_pos
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hpos z hz).1
  have hden_pos : (0 : ℝ) < ((k : ℝ) * (L : ℝ)) ^ k := by positivity
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hprod_pos) hden_pos] at hlt_pow
  have hnat_core : (k * L) ^ k < d ^ k * (xs.map (fun x => x.1)).prod := by
    have hlt_cast : (((k * L) ^ k : ℕ) : ℝ) < ((d ^ k * (xs.map (fun x => x.1)).prod : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, one_mul] using hlt_pow
    exact_mod_cast hlt_cast
  have hnat_P : (k * L) ^ k < d ^ k * listProd xs :=
    lt_of_lt_of_le hnat_core (Nat.mul_le_mul_left _ (list_prod_le_listProd xs hpos))
  calc curM * (k * L) ^ k < curM * (d ^ k * listProd xs) := Nat.mul_lt_mul_of_pos_left hnat_P hcurM
    _ = d ^ k * (curM * listProd xs) := by ring
    _ ≤ d ^ k * MAX_M := Nat.mul_le_mul_left _ hmax

private lemma tailValid_pos :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2
  | _, [], _, _, hx => by simp at hx
  | _, (p, e) :: xs, ⟨_, hp, _, he, _, _, htail⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hp.pos, he⟩
    · exact tailValid_pos htail x hx'

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma tailValid_mono {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b) (hv : TailValid b xs) :
    TailValid a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by
    simp [listProd]
    exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hpq : p ∣ q := hp.dvd_of_dvd_pow h1
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      omega
    · exact not_dvd_listProd_of_lt htail hp (by omega) h2

private lemma sigma_listProd_eq_listSig :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → sigma (listProd xs) = listSig xs
  | _, [], _ => by simp [sigma, listProd, listSig]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, _, htail⟩ => by
    simp only [listProd, listSig]
    have hndvd : ¬ p ∣ listProd xs := not_dvd_listProd_of_lt htail hp (by omega)
    have hcop : Nat.Coprime (p ^ e) (listProd xs) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq hp e, sigma_listProd_eq_listSig htail]

private lemma tailValid_append {b : ℕ} {xs ys : List (ℕ × ℕ)} (hv : TailValid b (xs ++ ys)) :
    TailValid b xs ∧ ∃ c, TailValid c ys := by
  induction xs generalizing b with
  | nil => exact ⟨trivial, b, hv⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, h6, htail⟩ := hv
    obtain ⟨hxs, c, hys⟩ := ih htail
    exact ⟨⟨h1, h2, h3, h4, h5, h6, hxs⟩, c, hys⟩

private lemma listProd_append (xs ys : List (ℕ × ℕ)) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listSig, ih, mul_assoc]

private lemma listProd_gt_one {b : ℕ} {xs : List (ℕ × ℕ)} (hv : TailValid b xs) (hne : xs ≠ []) :
    1 < listProd xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, _, _, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private lemma tailValid_of_sorted :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      (∀ x ∈ xs, nextP ≤ x.1) →
      (∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ ¬ 3 ∣ sigPow x.1 x.2 ∧ ¬ 5 ∣ sigPow x.1 x.2) →
      xs.Pairwise (fun a b => a.1 < b.1) →
      TailValid nextP xs
  | _, [], _, _, _ => trivial
  | nextP, (p, e) :: xs, hge, hprop, hpw => by
    obtain ⟨hp, hodd, he, hns3, hns5⟩ := hprop (p, e) (List.mem_cons_self ..)
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    refine ⟨hge (p, e) (List.mem_cons_self ..), hp, hodd, he, hns3, hns5, ?_⟩
    apply tailValid_of_sorted
    · intro x hx
      have hlt : p < x.1 := hhead x hx
      have hxo : Odd x.1 := (hprop x (List.mem_cons_of_mem _ hx)).2.1
      obtain ⟨k1, hk1⟩ := hodd
      obtain ⟨k2, hk2⟩ := hxo
      omega
    · intro x hx
      exact hprop x (List.mem_cons_of_mem _ hx)
    · exact htail_pw

private def nextNo3 (p : ℕ) : ℕ := if p % 3 == 0 then p + 2 else p

private def next1Mod6 (p : ℕ) : ℕ :=
  let r := p % 6
  if r == 1 then p else p + (7 - r) % 6

private def tailMinProd (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailMinProd (c + 2) k

private def tailUbNum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailUbNum (c + 2) k

private def tailUbDen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    (c - 1) * tailUbDen (c + 2) k

private def quickOk (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0

private lemma quickOk_of_prime_ge17 {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    quickOk p = true := by
  unfold quickOk
  have hne : ∀ q, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hqp hmod
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod)
    exact hqp this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hne 3 (by decide) (by omega), hne 5 (by decide) (by omega)⟩,
    hne 7 (by decide) (by omega)⟩, hne 11 (by decide) (by omega)⟩,
    hne 13 (by decide) (by omega)⟩

private lemma next1Mod6_spec {p q : ℕ} (hpq : p ≤ q) (hq6 : q % 6 = 1) :
    next1Mod6 p ≤ q ∧ next1Mod6 p % 6 = 1 := by
  dsimp only [next1Mod6]
  have hr : p % 6 < 6 := Nat.mod_lt p (by decide)
  split_ifs with h1
  · simp only [beq_iff_eq] at h1
    exact ⟨hpq, h1⟩
  · simp only [beq_iff_eq] at h1
    interval_cases h : p % 6 <;> omega

private lemma nextNo3_le_of_prime {nextP p : ℕ} (hodd : Odd nextP) (hge5 : 5 ≤ nextP)
    (hnp : nextP ≤ p) (hp : p.Prime) (hp_odd : Odd p) : nextNo3 nextP ≤ p := by
  unfold nextNo3
  split_ifs with h3
  · simp only [beq_iff_eq] at h3
    have hne : p ≠ nextP := by
      rintro rfl
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
      omega
    obtain ⟨t1, ht1⟩ := hodd
    obtain ⟨t2, ht2⟩ := hp_odd
    omega
  · exact hnp

private lemma odd_nextNo3 {p : ℕ} (hodd : Odd p) : Odd (nextNo3 p) := by
  unfold nextNo3
  split_ifs
  · obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by ring⟩
  · exact hodd

private lemma tailMinProd_le_listProd :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _, _, _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hpe : nextNo3 nextP ≤ p ^ e := hc_le.trans (Nat.le_self_pow he.ne' p)
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have hrest : tailMinProd (nextNo3 nextP + 2) xs.length ≤ listProd xs :=
      tailMinProd_le_listProd hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    exact Nat.mul_le_mul hpe hrest

private lemma tailUbDen_pos (a k : ℕ) (ha : 2 ≤ a) : 0 < tailUbDen a k := by
  induction k generalizing a with
  | zero => simp [tailUbDen]
  | succ k ih =>
    simp only [tailUbDen]
    have hc : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
    exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))

private lemma tailUb_sound :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      listSig xs * tailUbDen nextP xs.length ≤ listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _ => by simp [listSig, listProd, tailUbDen, tailUbNum]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) ≤ p ^ e * nextNo3 nextP :=
      (sigPow_mul_pred_lt hc2 hc_le).le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hmul := Nat.mul_le_mul h1 h2
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ ≤ (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private lemma tailUb_strict :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) < p ^ e * nextNo3 nextP :=
      sigPow_mul_pred_lt hc2 hc_le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hpos : 0 < listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length := by
      apply Nat.mul_pos (listProd_pos htail)
      have : ∀ a k, 2 ≤ a → 0 < tailUbNum a k := by
        intro a k
        induction k generalizing a with
        | zero => intro _; simp [tailUbNum]
        | succ k ih =>
          intro ha
          simp only [tailUbNum]
          have hca : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
          exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))
      exact this _ _ (by omega)
    have hmul : (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) <
        (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := by
      calc (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length)
          ≤ (sigPow p e * (nextNo3 nextP - 1)) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_le_mul_left _ h2
        _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private def checkExcOne (pMin curM num d exc : ℕ) : Bool :=
  if num <= exc then true
  else
    let rhs := num - exc
    if rhs % d != 0 then true
    else
      let p := rhs / d
      if p < pMin then true
      else if curM * p > MAX_M then true
      else if p % 6 != 1 then true
      else if p % 5 == 4 then true
      else !quickOk p

private def checkLeafPow (curM curSig p pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe > MAX_M then true
    else
      let ok :=
        if sp % 3 == 0 then true
        else if sp % 5 == 0 then true
        else
          let m := curM * pe
          let sm := curSig * sp
          if SIG3 * sm > 2 * P3 * m then SIG3 * sm > 2 * P3 * m + 22 else true
      ok && checkLeafPow curM curSig p (pe * p) (sp + pe * p) fuel

private def checkLeafUniqueHigh (pMin curM curSig num d : ℕ) : Bool :=
  let p := num / d + 1
  if p < pMin then true
  else if curM * p * p > MAX_M then true
  else if !quickOk p then true
  else checkLeafPow curM curSig p (p * p) (1 + p + p * p) 16

private def checkRem2SF (curM curSig A6 B6 : ℕ) (checkHi : Bool) (p6 p6Hi d num : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * (p6 + 2) > MAX_M then true
    else
      let ok :=
        if quickOk p6 && p6 % 5 != 4 then
          let ok2 :=
            if (num - 2) % d != 0 then true
            else
              let p7 := (num - 2) / d
              if p7 < p6 + 2 then true
              else if curM * p6 * p7 > MAX_M then true
              else if p7 % 6 != 1 then true
              else if p7 % 5 == 4 then true
              else !quickOk p7
          if !ok2 then false
          else
            let ok22 :=
              if (num - 22) % d != 0 then true
              else
                let p7 := (num - 22) / d
                if p7 < p6 + 2 then true
                else if curM * p6 * p7 > MAX_M then true
                else if p7 % 6 != 1 then true
                else if p7 % 5 == 4 then true
                else !quickOk p7
            if !ok22 then false
            else if !checkHi then true
            else checkLeafUniqueHigh (p6 + 2) (curM * p6) (curSig * (p6 + 1)) num d
        else true
      ok && checkRem2SF curM curSig A6 B6 checkHi (p6 + 6) p6Hi (d + A6) (num + B6) fuel

private def checkRem2HighPow (curM curSig p6 pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * (p6 + 2) > MAX_M then true
    else
      let ok :=
        if sp % 3 == 0 then true
        else if sp % 5 == 0 then true
        else
          let nm := curM * pe
          let ns := curSig * sp
          let lhs := SIG3 * ns
          let rhs := 2 * P3 * nm
          if rhs <= lhs then true
          else
            let d := rhs - lhs
            checkExcOne (p6 + 2) nm lhs d 2 &&
            checkExcOne (p6 + 2) nm lhs d 22 &&
            checkLeafUniqueHigh (p6 + 2) nm ns lhs d
      ok && checkRem2HighPow curM curSig p6 (pe * p6) (sp + pe * p6) fuel

private def checkRem2High (curM curSig p6 p6Hi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * p6 * (p6 + 2) > MAX_M then true
    else
      let ok := if quickOk p6 then checkRem2HighPow curM curSig p6 (p6 * p6) (1 + p6 + p6 * p6) 16 else true
      ok && checkRem2High curM curSig (p6 + 2) p6Hi fuel

private def checkPow (rem p curM curSig pe sp : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * tailMinProd (p + 2) (rem - 1) > MAX_M then true
    else
      let ok :=
        if sp % 3 == 0 then true
        else if sp % 5 == 0 then true
        else
          let nm := curM * pe
          let ns := curSig * sp
          if SIG3 * ns < 2 * P3 * nm then f nm ns else true
      ok && checkPow rem p curM curSig (pe * p) (sp + pe * p) f fuel

private def checkLoop (rem p curM curSig lhs rhs : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * tailMinProd p rem > MAX_M then true
    else if lhs * tailUbNum p rem <= rhs * tailUbDen p rem then true
    else
      let ok := if quickOk p then checkPow rem p curM curSig p (1 + p) (f (p + 2)) 16 else true
      ok && checkLoop rem (p + 2) curM curSig lhs rhs f fuel

private def checkAmgm (rem curM curSig : ℕ) : Bool :=
  let lhsPrev := SIG3_PREV * curSig
  let rhsPrev := 2 * P3_PREV * curM
  if rhsPrev <= lhsPrev then true
  else
    let dPrev := rhsPrev - lhsPrev
    if curM * (rem * lhsPrev) ^ rem < dPrev ^ rem * MAX_M then false else true

private def checkBox : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => false
  | 2, pMin, curM, curSig =>
    let B := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if rhs <= B then true
    else if checkAmgm 2 curM curSig then true
    else
      let A := rhs - B
      let pJump := B / A + 1
      let pJumpOdd := if pJump % 2 == 0 then pJump + 1 else pJump
      let pStart := max pMin pJumpOdd
      if curM * tailMinProd pStart 2 > MAX_M then true
      else if B * tailUbNum pStart 2 <= rhs * tailUbDen pStart 2 then true
      else
        let p6Hi := (2 * B) / A + 2
        let p6Start := next1Mod6 pStart
        let checkHi := !(curM * p6Start * (p6Start + 2) * (p6Start + 2) > MAX_M)
        checkRem2SF curM curSig (6 * A) (6 * B) checkHi p6Start p6Hi (A * p6Start - B) (B * (p6Start + 1)) 200 &&
        checkRem2High curM curSig pStart p6Hi 40
  | rem + 3, pMin, curM, curSig =>
    let B := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if rhs <= B then true
    else if checkAmgm (rem + 3) curM curSig then true
    else
      let A := rhs - B
      let pJump := B / A + 1
      let pJumpOdd := if pJump % 2 == 0 then pJump + 1 else pJump
      let pStart := max pMin pJumpOdd
      if curM * tailMinProd pStart (rem + 3) > MAX_M then true
      else if B * tailUbNum pStart (rem + 3) <= rhs * tailUbDen pStart (rem + 3) then true
      else checkLoop (rem + 3) pStart curM curSig B rhs (fun np nm ns => checkBox (rem + 2) np nm ns) 300

private def checkFive (f : ℕ → ℕ → Bool) (pe5 sp5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if pe5 * tailMinProd 17 7 > MAX_M then true
    else
      let ok := if sp5 % 3 == 0 then true else if sp5 % 5 == 0 then true else f pe5 sp5
      ok && checkFive f (pe5 * 25) (sp5 + pe5 * 5 + pe5 * 25) fuel

private theorem checkCase2_ok : checkFive (checkBox 7 17) 25 31 14 = true := by decide +kernel

private lemma checkAmgm_eq_false {rem curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hlen : xs.length = rem) (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hprev : SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs))
    (hmax : curM * listProd xs ≤ MAX_M) :
    checkAmgm rem curM curSig = false := by
  obtain ⟨hlt, hamgm⟩ := amgm_tail_bound hcurM hcurSig hne hpos hprev hmax
  rw [hlen] at hamgm
  unfold checkAmgm
  have h1 : ¬ (2 * P3_PREV * curM ≤ SIG3_PREV * curSig) := Nat.not_le_of_gt hlt
  simp only [h1, ite_false, hamgm, ite_true]

private lemma prime_mod6_and_mod5 {p : ℕ} (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p)
    (hns3 : ¬ 3 ∣ sigPow p 1) (hns5 : ¬ 5 ∣ sigPow p 1) :
    p % 6 = 1 ∧ p % 5 ≠ 4 := by
  rw [sigPow_one] at hns3 hns5
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_pr).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h1p3 : (1 + p) % 3 ≠ 0 := fun h => hns3 (Nat.dvd_of_mod_eq_zero h)
  have hp3_1 : p % 3 = 1 := by omega
  have h1p5 : (1 + p) % 5 ≠ 0 := fun h => hns5 (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨t, ht⟩ := hp_odd
  exact ⟨by omega, by omega⟩

private lemma checkExcOne_sound {pMin curM curSig d exc p : ℕ}
    (hchk : checkExcOne pMin curM (SIG3 * curSig) d exc = true)
    (hd : d = 2 * P3 * curM - SIG3 * curSig)
    (hpref : SIG3 * curSig < 2 * P3 * curM)
    (hp_ge : pMin ≤ p) (hp_pr : p.Prime) (hp17 : 17 ≤ p)
    (hp_odd : Odd p) (hns3 : ¬ 3 ∣ sigPow p 1) (hns5 : ¬ 5 ∣ sigPow p 1)
    (hmax : curM * p ≤ MAX_M)
    (hexc : SIG3 * (curSig * sigPow p 1) = 2 * P3 * (curM * p) + exc) : False := by
  have hd_pos : 0 < d := by omega
  have ⟨hp6, hp5⟩ := prime_mod6_and_mod5 hp_pr hp17 hp_odd hns3 hns5
  rw [sigPow_one] at hexc
  have hlin : d * p + exc = SIG3 * curSig := by
    have h1 : SIG3 * curSig + SIG3 * curSig * p = 2 * P3 * curM * p + exc := by linarith
    have h2 : (d + SIG3 * curSig) * p = 2 * P3 * curM * p := by
      have : d + SIG3 * curSig = 2 * P3 * curM := by omega
      rw [this]
    nlinarith
  have hdp_pos : 0 < d * p := Nat.mul_pos hd_pos (by omega)
  have hlhs_gt : exc < SIG3 * curSig := by omega
  have hrhs_eq : SIG3 * curSig - exc = d * p := by omega
  have hmod0 : (SIG3 * curSig - exc) % d = 0 := by rw [hrhs_eq, mul_comm]; exact Nat.mul_mod_left p d
  have hdiv : (SIG3 * curSig - exc) / d = p := by
    rw [hrhs_eq, Nat.mul_div_cancel_left p hd_pos]
  have hqk : quickOk p = true := quickOk_of_prime_ge17 hp_pr hp17
  unfold checkExcOne at hchk
  have h1 : ¬ (SIG3 * curSig ≤ exc) := by omega
  have h2 : ((SIG3 * curSig - exc) % d != 0) = false := by simp [hmod0]
  have h3 : ¬ (p < pMin) := by omega
  have h4 : ¬ (curM * p > MAX_M) := by omega
  have h5 : (p % 6 != 1) = false := by simp [hp6]
  have h6 : (p % 5 == 4) = false := beq_false_of_ne hp5
  simp only [h1, ite_false, h2, Bool.false_eq_true, hdiv, h3, h4, h5, h6, hqk, Bool.not_true] at hchk

private lemma checkLeafPow_sound {curM curSig p e : ℕ}
    (hp1 : 1 ≤ p) (hns3 : ¬ 3 ∣ sigPow p e) (hns5 : ¬ 5 ∣ sigPow p e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + 22) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkLeafPow curM curSig p (p ^ j) (sigPow p j) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkLeafPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkLeafPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hle : curM * p ^ j ≤ MAX_M := (Nat.mul_le_mul_left curM hpow_le).trans hmax
    have hnot : ¬ (curM * p ^ j > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq
      have hmod3 : (sigPow p j % 3 == 0) = false :=
        beq_false_of_ne (fun h0 => hns3 (Nat.dvd_of_mod_eq_zero h0))
      have hmod5 : (sigPow p j % 5 == 0) = false :=
        beq_false_of_ne (fun h0 => hns5 (Nat.dvd_of_mod_eq_zero h0))
      simp only [hmod3, hmod5, Bool.false_eq_true, ite_false, hab, ite_true,
        decide_eq_true_eq] at hok
      omega
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkLeafPow_sound hp1 hns3 hns5 hmax hab hsmall fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLeafUniqueHigh_sound {pMin curM curSig d p e : ℕ}
    (hchk : checkLeafUniqueHigh pMin curM curSig (SIG3 * curSig) d = true)
    (hd : d = 2 * P3 * curM - SIG3 * curSig)
    (hpref : SIG3 * curSig < 2 * P3 * curM)
    (hcs_pos : 0 < curSig)
    (hp_ge : pMin ≤ p) (hp_pr : p.Prime) (hp17 : 17 ≤ p)
    (he2 : 2 ≤ e) (hns3 : ¬ 3 ∣ sigPow p e) (hns5 : ¬ 5 ∣ sigPow p e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + 22) : False := by
  set num := SIG3 * curSig
  have hd_pos : 0 < d := by omega
  have hnum_gt22 : 22 < num := by
    have : SIG3 ≤ num := Nat.le_mul_of_pos_right SIG3 hcs_pos
    have : 22 < SIG3 := by norm_num [SIG3]
    omega
  have he_eq : e = (e - 1) + 1 := by omega
  have hsig_split : sigPow p e = sigPow p (e - 1) + p ^ e := by
    conv_lhs => rw [he_eq]
    rw [sigPow_succ, ← he_eq]
  have hd_add : d + num = 2 * P3 * curM := by omega
  have hmul_eq : num * sigPow p (e - 1) ≤ d * p ^ e + 22 ∧ d * p ^ e < num * sigPow p (e - 1) := by
    have h1 : SIG3 * (curSig * sigPow p e) = num * sigPow p (e - 1) + num * p ^ e := by
      rw [hsig_split]; ring
    have h2 : 2 * P3 * (curM * p ^ e) = d * p ^ e + num * p ^ e := by
      calc 2 * P3 * (curM * p ^ e) = (2 * P3 * curM) * p ^ e := by ring
        _ = (d + num) * p ^ e := by rw [← hd_add]
        _ = d * p ^ e + num * p ^ e := by ring
    omega
  have hp_lo : num / d + 1 ≤ p := by
    have hge := sigPow_ge_one_add_last (p := p) (k := e - 1) (by omega)
    have h1 : num + num * p ^ (e - 1) ≤ num * sigPow p (e - 1) := by
      have : num * (1 + p ^ (e - 1)) = num + num * p ^ (e - 1) := by ring
      rw [← this]; exact Nat.mul_le_mul_left num hge
    have h2 : num * p ^ (e - 1) < d * p ^ e := by omega
    have hpe : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [he_eq]
      rw [pow_succ, mul_comm]
    rw [hpe] at h2
    have h3 : num * p ^ (e - 1) < (d * p) * p ^ (e - 1) := by simpa [mul_assoc] using h2
    have h4 : num < d * p := Nat.lt_of_mul_lt_mul_right h3
    have h5 : num / d < p := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact h4)
    omega
  have hp_hi : p ≤ num / d + 1 := by
    have hpred := sigPow_mul_pred p (e - 1) (by omega)
    have hpe1 : p ^ (e - 1 + 1) = p ^ e := by rw [← he_eq]
    rw [hpe1] at hpred
    have hlt1 : sigPow p (e - 1) * (p - 1) < p ^ e := by omega
    have h1 : d * p ^ e * (p - 1) < num * sigPow p (e - 1) * (p - 1) :=
      Nat.mul_lt_mul_of_pos_right hmul_eq.2 (by omega)
    have h2 : num * (sigPow p (e - 1) * (p - 1)) < num * p ^ e :=
      Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
    have h3 : (d * (p - 1)) * p ^ e < num * p ^ e := by
      calc (d * (p - 1)) * p ^ e = d * p ^ e * (p - 1) := by ring
        _ < num * sigPow p (e - 1) * (p - 1) := h1
        _ = num * (sigPow p (e - 1) * (p - 1)) := by ring
        _ < num * p ^ e := h2
    have h4 : d * (p - 1) < num := Nat.lt_of_mul_lt_mul_right h3
    have h5 : p - 1 ≤ num / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
    omega
  have hp_eq : num / d + 1 = p := by omega
  have hp2_le : curM * p * p ≤ MAX_M := by
    have h1 : p * p ≤ p ^ e := by rw [← pow_two]; exact Nat.pow_le_pow_right hp_pr.pos he2
    have h2 : curM * p * p = curM * (p * p) := by ring
    rw [h2]; exact (Nat.mul_le_mul_left curM h1).trans hmax
  have hqk : quickOk p = true := quickOk_of_prime_ge17 hp_pr hp17
  unfold checkLeafUniqueHigh at hchk
  change (if num / d + 1 < pMin then true
    else if curM * (num / d + 1) * (num / d + 1) > MAX_M then true
    else if !quickOk (num / d + 1) then true
    else checkLeafPow curM curSig (num / d + 1) ((num / d + 1) * (num / d + 1))
      (1 + (num / d + 1) + (num / d + 1) * (num / d + 1)) 16) = true at hchk
  rw [hp_eq] at hchk
  have h1 : ¬ (p < pMin) := by omega
  have h2 : ¬ (curM * p * p > MAX_M) := by omega
  simp only [h1, h2, hqk, Bool.not_true, Bool.false_eq_true, ite_false] at hchk
  have h2eq : p * p = p ^ 2 := (pow_two p).symm
  have hs2eq : 1 + p + p * p = sigPow p 2 := (sigPow_two p).symm
  rw [hs2eq, h2eq] at hchk
  exact checkLeafPow_sound hp_pr.pos hns3 hns5 hmax hab hsmall 16 2 (by decide) he2 hchk

private lemma checkRem2SF_sound {curM curSig A B p6 p7 e7 : ℕ}
    (hA : A = 2 * P3 * curM - SIG3 * curSig) (hB : B = SIG3 * curSig)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM) (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6)
    (hp6_ns3 : ¬ 3 ∣ sigPow p6 1) (hp6_ns5 : ¬ 5 ∣ sigPow p6 1)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : ¬ 3 ∣ sigPow p7 e7) (hp7_ns5 : ¬ 5 ∣ sigPow p7 e7)
    (hmax : curM * (p6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)))
    (hexc : SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 * p7 ^ e7)) + 2 ∨
            SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 * p7 ^ e7)) + 22)
    (hpref6 : SIG3 * (curSig * sigPow p6 1) < 2 * P3 * (curM * p6))
    {p6Hi : ℕ} (hp6_hi : p6 ≤ p6Hi) :
    ∀ (checkHi : Bool),
      (checkHi = false → curM * p6 * (p6 + 2) * (p6 + 2) > MAX_M) →
      ∀ fuel q, q % 6 = 1 → q ≤ p6 → B < A * q →
        checkRem2SF curM curSig (6 * A) (6 * B) checkHi q p6Hi (A * q - B) (B * (q + 1)) fuel = true → False
  | _, _, 0, _, _, _, _, hchk => by simp [checkRem2SF] at hchk
  | checkHi, hhi_spec, fuel + 1, q, hq6, hqp6, hq_gt, hchk => by
    unfold checkRem2SF at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hq_le_max : curM * q * (q + 2) ≤ MAX_M := by
      have h1 : q * (q + 2) ≤ p6 * p7 ^ e7 := by
        have hq2 : q + 2 ≤ p7 ^ e7 := (by omega : q + 2 ≤ p7).trans (Nat.le_self_pow he7.ne' p7)
        exact Nat.mul_le_mul hqp6 hq2
      have : curM * q * (q + 2) = curM * (q * (q + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM h1).trans hmax
    have hnot2 : ¬ (curM * q * (q + 2) > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p6
    · subst hqp_eq
      have ⟨_, hp6_m5⟩ := prime_mod6_and_mod5 hp6_pr hp6_17 hp6_odd hp6_ns3 hp6_ns5
      have hqk6 : quickOk q = true := quickOk_of_prime_ge17 hp6_pr hp6_17
      have h5b : (q % 5 != 4) = true := bne_iff_ne.mpr hp6_m5
      simp only [hqk6, h5b, and_self, ite_true] at hok
      set nm := curM * q
      set ns := curSig * (q + 1)
      have hnum_eq : B * (q + 1) = SIG3 * ns := by rw [hB]; dsimp [ns]; ring
      have hd_eq : A * q - B = 2 * P3 * nm - SIG3 * ns := by
        have h1 : (A + B) * q = 2 * P3 * nm := by
          have hAB : A + B = 2 * P3 * curM := by omega
          rw [hAB]; dsimp [nm]; ring
        have h2 : B * (q + 1) = B * q + B := by ring
        have h3 : A * q + B * q = (A + B) * q := by ring
        rw [← hnum_eq]
        omega
      have hpref_nm : SIG3 * ns < 2 * P3 * nm := by
        rw [sigPow_one] at hpref6
        have : q + 1 = 1 + q := by ring
        simpa [nm, ns, this] using hpref6
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by
        rw [sigPow_one] at hab
        have : q + 1 = 1 + q := by ring
        simpa [nm, ns, this, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + 2 ∨
          SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + 22 := by
        rw [sigPow_one] at hexc
        have : q + 1 = 1 + q := by ring
        simpa [nm, ns, this, mul_assoc] using hexc
      set b2 : Bool :=
        if (B * (q + 1) - 2) % (A * q - B) != 0 then true
        else
          let p7_c := (B * (q + 1) - 2) / (A * q - B)
          if p7_c < q + 2 then true
          else if curM * q * p7_c > MAX_M then true
          else if p7_c % 6 != 1 then true
          else if p7_c % 5 == 4 then true
          else !quickOk p7_c
      set b22 : Bool :=
        if (B * (q + 1) - 22) % (A * q - B) != 0 then true
        else
          let p7_c := (B * (q + 1) - 22) / (A * q - B)
          if p7_c < q + 2 then true
          else if curM * q * p7_c > MAX_M then true
          else if p7_c % 6 != 1 then true
          else if p7_c % 5 == 4 then true
          else !quickOk p7_c
      change (if (!b2) = true then false else if (!b22) = true then false
        else if (!checkHi) = true then true
        else checkLeafUniqueHigh (q + 2) nm ns (B * (q + 1)) (A * q - B)) = true at hok
      have hok2_true : b2 = true := by
        cases hb : b2
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hok2_true] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      have hok22_true : b22 = true := by
        cases hb : b22
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hok22_true] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      by_cases he7_1 : e7 = 1
      · subst he7_1
        rw [pow_one] at hmax_nm hab_nm hexc_nm
        have hB_gt22 : 22 < B * (q + 1) := by
          have : SIG3 ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right SIG3 hcs_pos
          have : 22 < SIG3 := by norm_num [SIG3]
          nlinarith
        rcases hexc_nm with h2 | h22
        · have hchk2 : checkExcOne (q + 2) nm (SIG3 * ns) (A * q - B) 2 = true := by
            unfold checkExcOne
            rw [← hnum_eq]
            have hn2 : ¬ (B * (q + 1) ≤ 2) := by omega
            simp only [hn2, ite_false]
            exact hok2_true
          exact checkExcOne_sound hchk2 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd hp7_ns3 hp7_ns5 hmax_nm h2
        · have hchk22 : checkExcOne (q + 2) nm (SIG3 * ns) (A * q - B) 22 = true := by
            unfold checkExcOne
            rw [← hnum_eq]
            have hn22 : ¬ (B * (q + 1) ≤ 22) := by omega
            simp only [hn22, ite_false]
            exact hok22_true
          exact checkExcOne_sound hchk22 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd hp7_ns3 hp7_ns5 hmax_nm h22
      · have he7_2 : 2 ≤ e7 := by omega
        have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 22 := by
          rcases hexc_nm with h2 | h22 <;> omega
        cases hch : checkHi
        · have hgt := hhi_spec hch
          have hle2 : curM * q * (q + 2) * (q + 2) ≤ MAX_M := by
            have h1 : (q + 2) * (q + 2) ≤ p7 ^ e7 := by
              have hq7' : q + 2 ≤ p7 := hp7_ge
              calc (q + 2) * (q + 2) ≤ p7 * p7 := Nat.mul_le_mul hq7' hq7'
                _ = p7 ^ 2 := (pow_two p7).symm
                _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.pos he7_2
            calc curM * q * (q + 2) * (q + 2) = curM * (q * ((q + 2) * (q + 2))) := by ring
              _ ≤ curM * (q * p7 ^ e7) := Nat.mul_le_mul_left curM (Nat.mul_le_mul_left q h1)
              _ ≤ MAX_M := hmax
          dsimp [nm] at hgt
          omega
        · rw [hch] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
          rw [hnum_eq] at hok
          exact checkLeafUniqueHigh_sound hok hd_eq hpref_nm (Nat.mul_pos hcs_pos (by omega))
            hp7_ge hp7_pr (by omega) he7_2 hp7_ns3 hp7_ns5 hmax_nm hab_nm hsmall
    · have ⟨hp6_m6, _⟩ := prime_mod6_and_mod5 hp6_pr hp6_17 hp6_odd hp6_ns3 hp6_ns5
      have hq6_le : q + 6 ≤ p6 := by omega
      have hd_next : A * q - B + 6 * A = A * (q + 6) - B := by
        have : A * (q + 6) = A * q + 6 * A := by ring
        omega
      have hnum_next : B * (q + 1) + 6 * B = B * (q + 6 + 1) := by ring
      rw [hd_next, hnum_next] at hrec
      have hq_next_gt : B < A * (q + 6) := by
        have : A * q ≤ A * (q + 6) := Nat.mul_le_mul_left A (by omega)
        omega
      exact checkRem2SF_sound hA hB hpref0 hcs_pos hp6_pr hp6_17 hp6_odd hp6_ns3 hp6_ns5
        hp7_ge hp7_pr hp7_odd he7 hp7_ns3 hp7_ns5 hmax hab hexc hpref6 hp6_hi
        checkHi hhi_spec fuel (q + 6) (by omega) hq6_le hq_next_gt hrec

private lemma checkRem2HighPow_sound {curM curSig p6 e6 p7 e7 : ℕ}
    (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_ns3 : ¬ 3 ∣ sigPow p6 e6) (hp6_ns5 : ¬ 5 ∣ sigPow p6 e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_17 : 17 ≤ p7) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : ¬ 3 ∣ sigPow p7 e7) (hp7_ns5 : ¬ 5 ∣ sigPow p7 e7)
    (hmax : curM * (p6 ^ e6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)))
    (hexc : SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + 2 ∨
            SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + 22)
    (hpref6 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6)) :
    ∀ fuel j, 2 ≤ j → j ≤ e6 →
      checkRem2HighPow curM curSig p6 (p6 ^ j) (sigPow p6 j) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkRem2HighPow] at hchk
  | fuel + 1, j, hj2, hje, hchk => by
    unfold checkRem2HighPow at hchk
    have hpow_le : p6 ^ j ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6_pr.pos hje
    have hp7_le : p6 + 2 ≤ p7 ^ e7 := hp7_ge.trans (Nat.le_self_pow he7.ne' p7)
    have hle : curM * p6 ^ j * (p6 + 2) ≤ MAX_M := by
      have : curM * p6 ^ j * (p6 + 2) = curM * (p6 ^ j * (p6 + 2)) := by ring
      rw [this]
      exact (Nat.mul_le_mul_left curM (Nat.mul_le_mul hpow_le hp7_le)).trans hmax
    have hnot : ¬ (curM * p6 ^ j * (p6 + 2) > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e6
    · subst hjeq
      have hmod3 : (sigPow p6 j % 3 == 0) = false :=
        beq_false_of_ne (fun h0 => hp6_ns3 (Nat.dvd_of_mod_eq_zero h0))
      have hmod5 : (sigPow p6 j % 5 == 0) = false :=
        beq_false_of_ne (fun h0 => hp6_ns5 (Nat.dvd_of_mod_eq_zero h0))
      have hnot_rhs : ¬ (2 * P3 * (curM * p6 ^ j) ≤ SIG3 * (curSig * sigPow p6 j)) := by omega
      simp only [hmod3, hmod5, Bool.false_eq_true, ite_false, hnot_rhs, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hchk2, hchk22⟩, hchkHi⟩
      set nm := curM * p6 ^ j
      set ns := curSig * sigPow p6 j
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by
        simpa [nm, ns, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + 2 ∨
          SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + 22 := by
        simpa [nm, ns, mul_assoc] using hexc
      by_cases he7_1 : e7 = 1
      · subst he7_1
        rw [pow_one] at hmax_nm hab_nm hexc_nm
        rcases hexc_nm with h2 | h22
        · exact checkExcOne_sound hchk2 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd hp7_ns3 hp7_ns5 hmax_nm h2
        · exact checkExcOne_sound hchk22 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd hp7_ns3 hp7_ns5 hmax_nm h22
      · have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 22 := by
          rcases hexc_nm with h2 | h22 <;> omega
        have hns_pos : 0 < ns := by
          have : 0 < sigPow p6 j := by
            have h1 := sigPow_ge_two_terms (p := p6) (e := j) (by omega)
            have h2 := pow_pos hp6_pr.pos j
            omega
          exact Nat.mul_pos hcs_pos this
        exact checkLeafUniqueHigh_sound hchkHi rfl hpref6 hns_pos hp7_ge hp7_pr hp7_17
          (by omega) hp7_ns3 hp7_ns5 hmax_nm hab_nm hsmall
    · have hnext_pe : p6 ^ j * p6 = p6 ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p6 j + p6 ^ j * p6 = sigPow p6 (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkRem2HighPow_sound hcs_pos hp6_pr hp6_ns3 hp6_ns5 hp7_ge hp7_pr hp7_17 hp7_odd
        he7 hp7_ns3 hp7_ns5 hmax hab hexc hpref6 fuel (j + 1) (by omega) (by omega) hrec

private lemma checkRem2High_sound {curM curSig p6 e6 p7 e7 p6Hi : ℕ}
    (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6) (he6_2 : 2 ≤ e6)
    (hp6_ns3 : ¬ 3 ∣ sigPow p6 e6) (hp6_ns5 : ¬ 5 ∣ sigPow p6 e6) (hp6_hi : p6 ≤ p6Hi)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_17 : 17 ≤ p7) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : ¬ 3 ∣ sigPow p7 e7) (hp7_ns5 : ¬ 5 ∣ sigPow p7 e7)
    (hmax : curM * (p6 ^ e6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)))
    (hexc : SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + 2 ∨
            SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + 22)
    (hpref6 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6)) :
    ∀ fuel q, Odd q → q ≤ p6 → checkRem2High curM curSig q p6Hi fuel = true → False
  | 0, _, _, _, hchk => by simp [checkRem2High] at hchk
  | fuel + 1, q, hq_odd, hqp6, hchk => by
    unfold checkRem2High at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hle : curM * q * q * (q + 2) ≤ MAX_M := by
      have hq2 : q * q ≤ p6 ^ e6 := by
        calc q * q ≤ p6 * p6 := Nat.mul_le_mul hqp6 hqp6
          _ = p6 ^ 2 := (pow_two p6).symm
          _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6_pr.pos he6_2
      have hq3 : q + 2 ≤ p7 ^ e7 := (by omega : q + 2 ≤ p7).trans (Nat.le_self_pow he7.ne' p7)
      have : curM * q * q * (q + 2) = curM * ((q * q) * (q + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM (Nat.mul_le_mul hq2 hq3)).trans hmax
    have hnot2 : ¬ (curM * q * q * (q + 2) > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p6
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge17 hp6_pr hp6_17
      simp only [hqk, ite_true] at hok
      have h2eq : q * q = q ^ 2 := (pow_two q).symm
      have hs2eq : 1 + q + q * q = sigPow q 2 := (sigPow_two q).symm
      rw [hs2eq, h2eq] at hok
      exact checkRem2HighPow_sound hcs_pos hp6_pr hp6_ns3 hp6_ns5 hp7_ge hp7_pr hp7_17 hp7_odd
        he7 hp7_ns3 hp7_ns5 hmax hab hexc hpref6 16 2 (by decide) he6_2 hok
    · have hq2_le : q + 2 ≤ p6 := by
        obtain ⟨t1, ht1⟩ := hq_odd
        obtain ⟨t2, ht2⟩ := hp6_odd
        omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkRem2High_sound hcs_pos hp6_pr hp6_17 hp6_odd he6_2 hp6_ns3 hp6_ns5 hp6_hi
        hp7_ge hp7_pr hp7_17 hp7_odd he7 hp7_ns3 hp7_ns5 hmax hab hexc hpref6
        fuel (q + 2) hq2_odd hq2_le hrec

private lemma checkPow_sound {rem p curM curSig e : ℕ} {f : ℕ → ℕ → Bool}
    {xs : List (ℕ × ℕ)}
    (hp1 : 1 ≤ p) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (hlen : xs.length = rem - 1) (htv : TailValid (p + 2) xs)
    (hns3 : ¬ 3 ∣ sigPow p e) (hns5 : ¬ 5 ∣ sigPow p e)
    (hmax : curM * p ^ e * listProd xs ≤ MAX_M)
    (hpref : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e))
    (hf : f (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkPow rem p curM curSig (p ^ j) (sigPow p j) f fuel = true → False
  | 0, _, _, _, hchk => by simp [checkPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hmin : tailMinProd (p + 2) (rem - 1) ≤ listProd xs := by
      rw [← hlen]
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      exact tailMinProd_le_listProd hodd2 (by omega) htv
    have hle : curM * p ^ j * tailMinProd (p + 2) (rem - 1) ≤ MAX_M := by
      have h1 : curM * p ^ j ≤ curM * p ^ e := Nat.mul_le_mul_left curM hpow_le
      exact (Nat.mul_le_mul h1 hmin).trans hmax
    have hnot : ¬ (curM * p ^ j * tailMinProd (p + 2) (rem - 1) > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq
      have hmod3 : (sigPow p j % 3 == 0) = false :=
        beq_false_of_ne (fun h0 => hns3 (Nat.dvd_of_mod_eq_zero h0))
      have hmod5 : (sigPow p j % 5 == 0) = false :=
        beq_false_of_ne (fun h0 => hns5 (Nat.dvd_of_mod_eq_zero h0))
      simp only [hmod3, hmod5, Bool.false_eq_true, ite_false, hpref, ite_true] at hok
      exact hf hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkPow_sound hp1 hp_odd hp5 hlen htv hns3 hns5 hmax hpref hf fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLoop_sound {rem curM curSig p e : ℕ} {xs : List (ℕ × ℕ)}
    {f : ℕ → ℕ → ℕ → Bool}
    (hrem : 2 ≤ rem) (hlen : xs.length = rem - 1)
    (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p) (he : 0 < e)
    (hns3 : ¬ 3 ∣ sigPow p e) (hns5 : ¬ 5 ∣ sigPow p e) (htv : TailValid (p + 2) xs)
    (hmax : curM * (p ^ e * listProd xs) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p ^ e * listProd xs)) < SIG3 * (curSig * (sigPow p e * listSig xs)))
    (hpref : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e))
    (hf : f (p + 2) (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel q, Odd q → 5 ≤ q → q ≤ p →
      checkLoop rem q curM curSig (SIG3 * curSig) (2 * P3 * curM) f fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLoop] at hchk
  | fuel + 1, q, hq_odd, hq5, hqp, hchk => by
    unfold checkLoop at hchk
    have htv_q : TailValid q ((p, e) :: xs) := ⟨hqp, hp_pr, hp_odd, he, hns3, hns5, htv⟩
    have hlen_full : ((p, e) :: xs).length = rem := by simp [hlen]; omega
    have hmin_le : tailMinProd q rem ≤ p ^ e * listProd xs := by
      rw [← hlen_full]
      exact tailMinProd_le_listProd hq_odd hq5 htv_q
    have hle : curM * tailMinProd q rem ≤ MAX_M :=
      (Nat.mul_le_mul_left curM hmin_le).trans hmax
    have hnot1 : ¬ (curM * tailMinProd q rem > MAX_M) := by omega
    have hub : (sigPow p e * listSig xs) * tailUbDen q rem <
        (p ^ e * listProd xs) * tailUbNum q rem := by
      rw [← hlen_full]
      exact tailUb_strict hq_odd hq5 htv_q (by simp)
    have hub_gt : (2 * P3 * curM) * tailUbDen q rem < (SIG3 * curSig) * tailUbNum q rem := by
      have hden_pos : 0 < tailUbDen q rem := tailUbDen_pos q rem (by omega)
      have h1 : (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem <
          (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := by
        have : 2 * P3 * (curM * (p ^ e * listProd xs)) = (2 * P3 * curM) * (p ^ e * listProd xs) := by ring
        have : SIG3 * (curSig * (sigPow p e * listSig xs)) = (SIG3 * curSig) * (sigPow p e * listSig xs) := by ring
        nlinarith
      have h2 : (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) ≤
          (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) :=
        Nat.mul_le_mul_left _ hub.le
      have h3 : (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem) <
          (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by
        calc (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem)
            = (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem := by ring
          _ < (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := h1
          _ = (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) := by ring
          _ ≤ (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := h2
          _ = (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum q rem ≤ (2 * P3 * curM) * tailUbDen q rem) := by
      omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge17 hp_pr hp17
      simp only [hqk, ite_true] at hok
      have hchk_pow : checkPow rem q curM curSig (q ^ 1) (sigPow q 1) (f (q + 2)) 16 = true := by
        simpa [pow_one, sigPow_one] using hok
      have hmax' : curM * q ^ e * listProd xs ≤ MAX_M := by rwa [mul_assoc]
      exact checkPow_sound hp_pr.pos hp_odd (by omega) hlen htv hns3 hns5 hmax' hpref hf 16 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by
        obtain ⟨t1, ht1⟩ := hq_odd
        obtain ⟨t2, ht2⟩ := hp_odd
        omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLoop_sound hrem hlen hp_pr hp17 hp_odd he hns3 hns5 htv hmax hab hpref hf
        fuel (q + 2) hq2_odd (by omega) hq2_le hrec

private lemma pJump_le_head {curM curSig p e : ℕ}
    (hp_odd : Odd p) (he : 0 < e)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (hpref1 : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e)) :
    let B := SIG3 * curSig
    let A := 2 * P3 * curM - B
    let pJump := B / A + 1
    (if pJump % 2 == 0 then pJump + 1 else pJump) ≤ p ∧
    Odd (if pJump % 2 == 0 then pJump + 1 else pJump) := by
  set B := SIG3 * curSig
  set A := 2 * P3 * curM - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = 2 * P3 * curM := by omega
  have htwo := sigPow_ge_two_terms (p := p) (e := e) he
  have h1 : B * (p ^ (e - 1) + p ^ e) < (A + B) * p ^ e := by
    have hmul : B * (p ^ (e - 1) + p ^ e) ≤ B * sigPow p e := Nat.mul_le_mul_left B htwo
    have hl : B * sigPow p e = SIG3 * (curSig * sigPow p e) := by dsimp [B]; ring
    have hr : (A + B) * p ^ e = 2 * P3 * (curM * p ^ e) := by rw [hAB]; ring
    omega
  have h2 : B * p ^ (e - 1) < A * p ^ e := by
    have : B * (p ^ (e - 1) + p ^ e) = B * p ^ (e - 1) + B * p ^ e := by ring
    have : (A + B) * p ^ e = A * p ^ e + B * p ^ e := by ring
    omega
  have hpe : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ, mul_comm]
  rw [hpe] at h2
  have h3 : B * p ^ (e - 1) < (A * p) * p ^ (e - 1) := by simpa [mul_assoc] using h2
  have h4 : B < A * p := Nat.lt_of_mul_lt_mul_right h3
  have h5 : B / A + 1 ≤ p := by
    have := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by rw [mul_comm]; exact h4)
    omega
  change (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1)) ≤ p ∧
    Odd (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1))
  split_ifs with hev
  · simp only [beq_iff_eq] at hev
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨by omega, ⟨(B / A + 1) / 2, by omega⟩⟩
  · simp only [beq_iff_eq] at hev
    exact ⟨h5, ⟨(B / A + 1) / 2, by omega⟩⟩

private lemma p6_le_p6Hi {curM curSig p6 e6 p7 e7 : ℕ}
    (hp6_17 : 17 ≤ p6) (hp7_ge : p6 + 2 ≤ p7)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (hpref1 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6))
    (he6 : 0 < e6)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7))) :
    p6 ≤ (2 * (SIG3 * curSig)) / (2 * P3 * curM - SIG3 * curSig) + 2 := by
  set B := SIG3 * curSig
  set A := 2 * P3 * curM - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = 2 * P3 * curM := by omega
  have hB_lt_Ap : B < A * p6 := by
    have htwo := sigPow_ge_two_terms (p := p6) (e := e6) he6
    have h1 : B * (p6 ^ (e6 - 1) + p6 ^ e6) < (A + B) * p6 ^ e6 := by
      have hmul : B * (p6 ^ (e6 - 1) + p6 ^ e6) ≤ B * sigPow p6 e6 := Nat.mul_le_mul_left B htwo
      have hl : B * sigPow p6 e6 = SIG3 * (curSig * sigPow p6 e6) := by dsimp [B]; ring
      have hr : (A + B) * p6 ^ e6 = 2 * P3 * (curM * p6 ^ e6) := by rw [hAB]; ring
      omega
    have h2 : B * p6 ^ (e6 - 1) < A * p6 ^ e6 := by
      have : B * (p6 ^ (e6 - 1) + p6 ^ e6) = B * p6 ^ (e6 - 1) + B * p6 ^ e6 := by ring
      have : (A + B) * p6 ^ e6 = A * p6 ^ e6 + B * p6 ^ e6 := by ring
      omega
    have hpe : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
      have : e6 = (e6 - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ, mul_comm]
    rw [hpe] at h2
    exact Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using h2)
  have hu6 : sigPow p6 e6 * (p6 - 1) < p6 ^ e6 * p6 := sigPow_mul_pred_lt (by omega) (le_refl p6)
  have hu7 : sigPow p7 e7 * (p6 + 1) < p7 ^ e7 * (p6 + 2) := by
    have := sigPow_mul_pred_lt (p := p7) (q := p6 + 2) (e := e7) (by omega) hp7_ge
    simpa using this
  have hprod_lt : (sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1)) <
      (p6 ^ e6 * p7 ^ e7) * (p6 * (p6 + 2)) := by
    have hmul := Nat.mul_lt_mul'' hu6 hu7
    calc (sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1))
        = (sigPow p6 e6 * (p6 - 1)) * (sigPow p7 e7 * (p6 + 1)) := by ring
      _ < (p6 ^ e6 * p6) * (p7 ^ e7 * (p6 + 2)) := hmul
      _ = (p6 ^ e6 * p7 ^ e7) * (p6 * (p6 + 2)) := by ring
  have hmain : (A + B) * ((p6 - 1) * (p6 + 1)) < B * (p6 * (p6 + 2)) := by
    have h1 : (A + B) * (p6 ^ e6 * p7 ^ e7) * ((p6 - 1) * (p6 + 1)) <
        B * (sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1)) := by
      have hpos : 0 < (p6 - 1) * (p6 + 1) := Nat.mul_pos (by omega) (by omega)
      have hl : (A + B) * (p6 ^ e6 * p7 ^ e7) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) := by rw [hAB]; ring
      have hr : B * (sigPow p6 e6 * sigPow p7 e7) = SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) := by dsimp [B]; ring
      rw [hl, hr]
      exact Nat.mul_lt_mul_of_pos_right hab hpos
    have h2 : B * ((sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1))) ≤
        B * ((p6 ^ e6 * p7 ^ e7) * (p6 * (p6 + 2))) := Nat.mul_le_mul_left B hprod_lt.le
    have h3 : (p6 ^ e6 * p7 ^ e7) * ((A + B) * ((p6 - 1) * (p6 + 1))) <
        (p6 ^ e6 * p7 ^ e7) * (B * (p6 * (p6 + 2))) := by
      calc (p6 ^ e6 * p7 ^ e7) * ((A + B) * ((p6 - 1) * (p6 + 1)))
          = (A + B) * (p6 ^ e6 * p7 ^ e7) * ((p6 - 1) * (p6 + 1)) := by ring
        _ < B * (sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1)) := h1
        _ = B * ((sigPow p6 e6 * sigPow p7 e7) * ((p6 - 1) * (p6 + 1))) := by ring
        _ ≤ B * ((p6 ^ e6 * p7 ^ e7) * (p6 * (p6 + 2))) := h2
        _ = (p6 ^ e6 * p7 ^ e7) * (B * (p6 * (p6 + 2))) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  by_contra hgt
  have hge : (2 * B) / A + 3 ≤ p6 := by omega
  have hA_p2 : 2 * B < A * (p6 - 2) := by
    have : (2 * B) / A < p6 - 2 := by omega
    have := (Nat.div_lt_iff_lt_mul hA_pos).mp this
    linarith
  have hsq : (p6 - 1) * (p6 + 1) + 1 = p6 * p6 := by
    have : (p6 - 1 + 1) * (p6 - 1 + 1) = p6 * p6 := by rw [Nat.sub_add_cancel (by omega)]
    have hsub : p6 + 1 = (p6 - 1) + 2 := by omega
    rw [hsub]; nlinarith
  have hAp2 : A * (p6 - 2) + 2 * A = A * p6 := by
    have : A * ((p6 - 2) + 2) = A * p6 := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  nlinarith

private lemma checkBox_sound :
    ∀ rem pMin curM curSig (xs : List (ℕ × ℕ)),
      checkBox rem pMin curM curSig = true →
      0 < curM → 0 < curSig → Odd pMin → 17 ≤ pMin → xs.length = rem → TailValid pMin xs →
      curM * listProd xs ≤ MAX_M →
      SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs) →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      (SIG3 * (curSig * listSig xs) = 2 * P3 * (curM * listProd xs) + 2 ∨
       SIG3 * (curSig * listSig xs) = 2 * P3 * (curM * listProd xs) + 22) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False
  | 0, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 1, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 2, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h17, hlen, htv, hmax, hprev, hab, hexc, hpref_all => by
    rcases xs with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · have hamgm_f : checkAmgm 2 curM curSig = false :=
        checkAmgm_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hprev hmax
      obtain ⟨hp6_ge, hp6_pr, hp6_odd, he6_pos, hp6_ns3, hp6_ns5,
        hp7_ge, hp7_pr, hp7_odd, he7_pos, hp7_ns3, hp7_ns5, _⟩ := htv
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] [(p6, e6), (p7, e7)] rfl (by simp)
        simpa [listProd, listSig] using h
      have hpref1 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6) := by
        have h := hpref_all [(p6, e6)] [(p7, e7)] rfl (by simp)
        simpa [listProd, listSig] using h
      set B := SIG3 * curSig
      set rhs := 2 * P3 * curM
      set A := rhs - B
      have hnot_rhs : ¬ (rhs ≤ B) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head hp6_odd he6_pos hpref0 hpref1
      set pJump := B / A + 1
      set pJumpOdd := if pJump % 2 == 0 then pJump + 1 else pJump
      set pStart := max pMin pJumpOdd
      have hpStart_le : pStart ≤ p6 := max_le hp6_ge hpj_le
      have hpStart_odd : Odd pStart := by
        dsimp [pStart]
        rcases le_total pMin pJumpOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hpStart_17 : 17 ≤ pStart := le_max_left _ _ |>.trans' h17
      have htv_s : TailValid pStart [(p6, e6), (p7, e7)] :=
        ⟨hpStart_le, hp6_pr, hp6_odd, he6_pos, hp6_ns3, hp6_ns5,
          hp7_ge, hp7_pr, hp7_odd, he7_pos, hp7_ns3, hp7_ns5, trivial⟩
      have hmin_le : tailMinProd pStart 2 ≤ listProd [(p6, e6), (p7, e7)] :=
        tailMinProd_le_listProd hpStart_odd (by omega) htv_s
      have hnot1 : ¬ (curM * tailMinProd pStart 2 > MAX_M) := by
        have := (Nat.mul_le_mul_left curM hmin_le).trans hmax
        omega
      have hub : listSig [(p6, e6), (p7, e7)] * tailUbDen pStart 2 <
          listProd [(p6, e6), (p7, e7)] * tailUbNum pStart 2 :=
        tailUb_strict hpStart_odd (by omega) htv_s (by simp)
      have hub_gt : rhs * tailUbDen pStart 2 < B * tailUbNum pStart 2 := by
        have hden_pos : 0 < tailUbDen pStart 2 := tailUbDen_pos pStart 2 (by omega)
        have h1 : rhs * listProd [(p6, e6), (p7, e7)] * tailUbDen pStart 2 <
            B * listSig [(p6, e6), (p7, e7)] * tailUbDen pStart 2 := by
          have : 2 * P3 * (curM * listProd [(p6, e6), (p7, e7)]) = rhs * listProd [(p6, e6), (p7, e7)] := by dsimp [rhs]; ring
          have : SIG3 * (curSig * listSig [(p6, e6), (p7, e7)]) = B * listSig [(p6, e6), (p7, e7)] := by dsimp [B]; ring
          nlinarith
        have h2 : B * (listSig [(p6, e6), (p7, e7)] * tailUbDen pStart 2) ≤
            B * (listProd [(p6, e6), (p7, e7)] * tailUbNum pStart 2) := Nat.mul_le_mul_left _ hub.le
        have h3 : listProd [(p6, e6), (p7, e7)] * (rhs * tailUbDen pStart 2) <
            listProd [(p6, e6), (p7, e7)] * (B * tailUbNum pStart 2) := by
          calc listProd [(p6, e6), (p7, e7)] * (rhs * tailUbDen pStart 2)
              = rhs * listProd [(p6, e6), (p7, e7)] * tailUbDen pStart 2 := by ring
            _ < B * listSig [(p6, e6), (p7, e7)] * tailUbDen pStart 2 := h1
            _ = B * (listSig [(p6, e6), (p7, e7)] * tailUbDen pStart 2) := by ring
            _ ≤ B * (listProd [(p6, e6), (p7, e7)] * tailUbNum pStart 2) := h2
            _ = listProd [(p6, e6), (p7, e7)] * (B * tailUbNum pStart 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hnot2 : ¬ (B * tailUbNum pStart 2 ≤ rhs * tailUbDen pStart 2) := by omega
      unfold checkBox at hchk
      change (if rhs ≤ B then true
        else if checkAmgm 2 curM curSig = true then true
        else if curM * tailMinProd pStart 2 > MAX_M then true
        else if B * tailUbNum pStart 2 ≤ rhs * tailUbDen pStart 2 then true
        else
          let p6Hi := (2 * B) / A + 2
          let p6Start := next1Mod6 pStart
          let checkHi := !(curM * p6Start * (p6Start + 2) * (p6Start + 2) > MAX_M)
          checkRem2SF curM curSig (6 * A) (6 * B) checkHi p6Start p6Hi (A * p6Start - B) (B * (p6Start + 1)) 200 &&
          checkRem2High curM curSig pStart p6Hi 40) = true at hchk
      simp only [hnot_rhs, hamgm_f, Bool.false_eq_true, hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hchkSF, hchkHi⟩
      have hlp : listProd [(p6, e6), (p7, e7)] = p6 ^ e6 * p7 ^ e7 := by simp [listProd]
      have hls : listSig [(p6, e6), (p7, e7)] = sigPow p6 e6 * sigPow p7 e7 := by simp [listSig]
      rw [hlp] at hmax hab hexc
      rw [hls] at hab hexc
      have hp6_hi : p6 ≤ (2 * B) / A + 2 :=
        p6_le_p6Hi (by omega) hp7_ge hpref0 hpref1 he6_pos hab
      by_cases he6_1 : e6 = 1
      · subst he6_1
        rw [pow_one] at hmax hab hexc hpref1
        have ⟨hp6_m6, _⟩ := prime_mod6_and_mod5 hp6_pr (by omega) hp6_odd hp6_ns3 hp6_ns5
        obtain ⟨hns_le, hns_m6⟩ := next1Mod6_spec hpStart_le hp6_m6
        have hns_gt : B < A * next1Mod6 pStart := by
          have hA_pos : 0 < A := by omega
          have h1 : B / A + 1 ≤ pJumpOdd := by
            dsimp [pJumpOdd, pJump]; split_ifs <;> omega
          have h2 : pJumpOdd ≤ next1Mod6 pStart := by
            have : pStart ≤ next1Mod6 pStart := by
              dsimp only [next1Mod6]; split_ifs <;> omega
            exact (le_max_right pMin pJumpOdd).trans this
          have h3 : B / A < next1Mod6 pStart := by omega
          have := (Nat.div_lt_iff_lt_mul hA_pos).mp h3
          linarith
        refine checkRem2SF_sound rfl rfl hpref0 hcs_pos hp6_pr (by omega) hp6_odd hp6_ns3 hp6_ns5
          hp7_ge hp7_pr hp7_odd he7_pos hp7_ns3 hp7_ns5 hmax hab hexc hpref1 hp6_hi
          (!(curM * next1Mod6 pStart * (next1Mod6 pStart + 2) * (next1Mod6 pStart + 2) > MAX_M)) ?_
          200 (next1Mod6 pStart) hns_m6 hns_le hns_gt hchkSF
        intro hf
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
        have hle_mon : curM * next1Mod6 pStart * (next1Mod6 pStart + 2) * (next1Mod6 pStart + 2) ≤
            curM * p6 * (p6 + 2) * (p6 + 2) := by
          have h1 : curM * next1Mod6 pStart ≤ curM * p6 := Nat.mul_le_mul_left curM hns_le
          have h2 : next1Mod6 pStart + 2 ≤ p6 + 2 := by omega
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
        omega
      · exact checkRem2High_sound hcs_pos hp6_pr (by omega) hp6_odd (by omega) hp6_ns3 hp6_ns5 hp6_hi
          hp7_ge hp7_pr (by omega) hp7_odd he7_pos hp7_ns3 hp7_ns5 hmax hab hexc hpref1
          40 pStart hpStart_odd hpStart_le hchkHi
    · simp at hlen
  | rem + 3, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h17, hlen, htv, hmax, hprev, hab, hexc, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, ys⟩
    · simp at hlen
    · have hamgm_f : checkAmgm (rem + 3) curM curSig = false :=
        checkAmgm_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hprev hmax
      obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, hp_ns3, hp_ns5, htv_ys⟩ := htv
      have hys_len : ys.length = rem + 2 := by simp at hlen; omega
      have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] ((p, e) :: ys) rfl (by simp)
        simpa [listProd, listSig] using h
      have hpref1 : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e) := by
        have h := hpref_all [(p, e)] ys rfl hys_ne
        simpa [listProd, listSig] using h
      set B := SIG3 * curSig
      set rhs := 2 * P3 * curM
      set A := rhs - B
      have hnot_rhs : ¬ (rhs ≤ B) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head hp_odd he_pos hpref0 hpref1
      set pJump := B / A + 1
      set pJumpOdd := if pJump % 2 == 0 then pJump + 1 else pJump
      set pStart := max pMin pJumpOdd
      have hpStart_le : pStart ≤ p := max_le hp_ge hpj_le
      have hpStart_odd : Odd pStart := by
        dsimp [pStart]
        rcases le_total pMin pJumpOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hpStart_17 : 17 ≤ pStart := le_max_left _ _ |>.trans' h17
      have htv_s : TailValid pStart ((p, e) :: ys) :=
        ⟨hpStart_le, hp_pr, hp_odd, he_pos, hp_ns3, hp_ns5, htv_ys⟩
      have hmin_le : tailMinProd pStart (rem + 3) ≤ listProd ((p, e) :: ys) := by
        rw [← hlen]
        exact tailMinProd_le_listProd hpStart_odd (by omega) htv_s
      have hnot1 : ¬ (curM * tailMinProd pStart (rem + 3) > MAX_M) := by
        have := (Nat.mul_le_mul_left curM hmin_le).trans hmax
        omega
      have hub : listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3) <
          listProd ((p, e) :: ys) * tailUbNum pStart (rem + 3) := by
        rw [← hlen]
        exact tailUb_strict hpStart_odd (by omega) htv_s (by simp)
      have hub_gt : rhs * tailUbDen pStart (rem + 3) < B * tailUbNum pStart (rem + 3) := by
        have hden_pos : 0 < tailUbDen pStart (rem + 3) := tailUbDen_pos pStart (rem + 3) (by omega)
        have h1 : rhs * listProd ((p, e) :: ys) * tailUbDen pStart (rem + 3) <
            B * listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3) := by
          have : 2 * P3 * (curM * listProd ((p, e) :: ys)) = rhs * listProd ((p, e) :: ys) := by dsimp [rhs]; ring
          have : SIG3 * (curSig * listSig ((p, e) :: ys)) = B * listSig ((p, e) :: ys) := by dsimp [B]; ring
          nlinarith
        have h2 : B * (listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3)) ≤
            B * (listProd ((p, e) :: ys) * tailUbNum pStart (rem + 3)) := Nat.mul_le_mul_left _ hub.le
        have h3 : listProd ((p, e) :: ys) * (rhs * tailUbDen pStart (rem + 3)) <
            listProd ((p, e) :: ys) * (B * tailUbNum pStart (rem + 3)) := by
          calc listProd ((p, e) :: ys) * (rhs * tailUbDen pStart (rem + 3))
              = rhs * listProd ((p, e) :: ys) * tailUbDen pStart (rem + 3) := by ring
            _ < B * listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3) := h1
            _ = B * (listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3)) := by ring
            _ ≤ B * (listProd ((p, e) :: ys) * tailUbNum pStart (rem + 3)) := h2
            _ = listProd ((p, e) :: ys) * (B * tailUbNum pStart (rem + 3)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hnot2 : ¬ (B * tailUbNum pStart (rem + 3) ≤ rhs * tailUbDen pStart (rem + 3)) := by omega
      unfold checkBox at hchk
      change (if rhs ≤ B then true
        else if checkAmgm (rem + 3) curM curSig = true then true
        else if curM * tailMinProd pStart (rem + 3) > MAX_M then true
        else if B * tailUbNum pStart (rem + 3) ≤ rhs * tailUbDen pStart (rem + 3) then true
        else checkLoop (rem + 3) pStart curM curSig B rhs (fun np nm ns => checkBox (rem + 2) np nm ns) 300) = true at hchk
      simp only [hnot_rhs, hamgm_f, Bool.false_eq_true, hnot1, hnot2, ite_false] at hchk
      refine checkLoop_sound (by omega) (by omega) hp_pr (by omega) hp_odd he_pos hp_ns3 hp_ns5 htv_ys
        hmax hab hpref1 ?_ 300 pStart hpStart_odd (by omega) hpStart_le hchk
      intro hsub_chk
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      have hnm_pos : 0 < curM * p ^ e := Nat.mul_pos hcm_pos (pow_pos hp_pr.pos e)
      have hns_pos : 0 < curSig * sigPow p e := by
        have : 0 < sigPow p e := by
          have h1 := sigPow_ge_two_terms (p := p) (e := e) he_pos
          have h2 := pow_pos hp_pr.pos e
          omega
        exact Nat.mul_pos hcs_pos this
      have hmax' : curM * p ^ e * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax
      have hprev' : SIG3_PREV * (curSig * sigPow p e * listSig ys) < 2 * P3_PREV * (curM * p ^ e * listProd ys) := by
        simpa [listProd, listSig, mul_assoc] using hprev
      have hab' : 2 * P3 * (curM * p ^ e * listProd ys) < SIG3 * (curSig * sigPow p e * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab
      have hexc' : SIG3 * (curSig * sigPow p e * listSig ys) = 2 * P3 * (curM * p ^ e * listProd ys) + 2 ∨
          SIG3 * (curSig * sigPow p e * listSig ys) = 2 * P3 * (curM * p ^ e * listProd ys) + 22 := by
        simpa [listProd, listSig, mul_assoc] using hexc
      refine checkBox_sound (rem + 2) (p + 2) (curM * p ^ e) (curSig * sigPow p e) ys
        hsub_chk hnm_pos hns_pos hodd2 (by omega) hys_len htv_ys hmax' hprev' hab' hexc' ?_
      intro pref suf hsplit hsuf
      have h := hpref_all ((p, e) :: pref) suf (by simp [hsplit]) hsuf
      simpa [listProd, listSig, mul_assoc] using h

private lemma checkFive_sound {f : ℕ → ℕ → Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hb_ev : Even b) (hns3_5 : ¬ 3 ∣ sigPow 5 b) (hns5_5 : ¬ 5 ∣ sigPow 5 b)
    (hlen : xs.length = 7) (htv : TailValid 17 xs)
    (hmax : 5 ^ b * listProd xs ≤ MAX_M)
    (hf : f (5 ^ b) (sigPow 5 b) = true → False) :
    ∀ fuel k, 1 ≤ k → 2 * k ≤ b →
      checkFive f (5 ^ (2 * k)) (sigPow 5 (2 * k)) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkFive] at hchk
  | fuel + 1, k, hk1, hkb, hchk => by
    unfold checkFive at hchk
    have hpow_le : 5 ^ (2 * k) ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hkb
    have hmin : tailMinProd 17 7 ≤ listProd xs := by
      rw [← hlen]
      exact tailMinProd_le_listProd ⟨8, rfl⟩ (by decide) htv
    have hle : 5 ^ (2 * k) * tailMinProd 17 7 ≤ MAX_M :=
      (Nat.mul_le_mul hpow_le hmin).trans hmax
    have hnot : ¬ (5 ^ (2 * k) * tailMinProd 17 7 > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hkeq : 2 * k = b
    · rw [hkeq] at hok
      have hmod3 : (sigPow 5 b % 3 == 0) = false :=
        beq_false_of_ne (fun h0 => hns3_5 (Nat.dvd_of_mod_eq_zero h0))
      have hmod5 : (sigPow 5 b % 5 == 0) = false :=
        beq_false_of_ne (fun h0 => hns5_5 (Nat.dvd_of_mod_eq_zero h0))
      simp only [hmod3, hmod5, Bool.false_eq_true, ite_false] at hok
      exact hf hok
    · obtain ⟨t, ht⟩ := hb_ev
      have hk_next : 2 * (k + 1) ≤ b := by omega
      have hpe_next : 5 ^ (2 * k) * 25 = 5 ^ (2 * (k + 1)) := by
        have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this, pow_add]
        norm_num
      have hsp_next : sigPow 5 (2 * k) + 5 ^ (2 * k) * 5 + 5 ^ (2 * k) * 25 =
          sigPow 5 (2 * (k + 1)) := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, sigPow_succ, sigPow_succ]
        have h2 : 5 ^ (2 * k + 1) = 5 ^ (2 * k) * 5 := by rw [pow_succ]
        have h3 : 5 ^ (2 * k + 1 + 1) = 5 ^ (2 * k) * 25 := by
          rw [pow_succ, pow_succ]; ring
        omega
      rw [hsp_next, hpe_next] at hrec
      exact checkFive_sound ⟨t, ht⟩ hns3_5 hns5_5 hlen htv hmax hf
        fuel (k + 1) (by omega) hk_next hrec

set_option maxHeartbeats 800000 in
theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5dvd h7ndvd ha8
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hnm
    exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  have h5m : 5 ∣ m := by
    have hcop53 : Nat.Coprime 5 (3 ^ a) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right a
    rw [hnm] at h5dvd
    exact hcop53.dvd_mul_left.mp h5dvd
  have h7m : ¬ 7 ∣ m := fun h => h7ndvd (h.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩)
  have h3a_eq : 3 ^ a = P3 := by rw [ha8]; norm_num [P3]
  have h3am_eq : 3 ^ (a - 1) = P3_PREV := by rw [ha8]; norm_num [P3_PREV]
  have hsig3a_eq : sigma (3 ^ a) = SIG3 := by rw [ha8]; exact sigma_three_pow_8
  have hsig3am_eq : sigma (3 ^ (a - 1)) = SIG3_PREV := by rw [ha8]; exact sigma_three_pow_7
  have hm_le : m ≤ MAX_M := by
    by_contra hgt
    have hval : 10 ^ 21 ≤ P3 * (MAX_M + 1) := by norm_num [P3, MAX_M]
    have h1 : P3 * (MAX_M + 1) ≤ P3 * m := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hgt)
    have h2 : 10 ^ 21 ≤ n := by rw [hnm, h3a_eq]; exact hval.trans h1
    exact not_le_of_gt hn_lt h2
  have hm_pf : m.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl
      exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩
      rw [hnm] at hpn
      have hcop3p : Nat.Coprime p (3 ^ a) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a
      exact hcop3p.dvd_mul_left.mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 8 := by
    rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  set b := m.factorization 5 with hb_def
  set q := m / 5 ^ b with hq_def
  have h5b_dvd : 5 ^ b ∣ m := Nat.ordProj_dvd m 5
  have hmq : m = 5 ^ b * q := (Nat.mul_div_cancel' h5b_dvd).symm
  have hb_pos : 1 ≤ b := (by decide : Nat.Prime 5).factorization_pos_of_dvd hm_ne h5m
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmq
    exact hm_ne hmq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_not5 : ¬ 5 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) hm_ne
  have hq_not3 : ¬ 3 ∣ q := fun h => hm_not3 (h.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_not7 : ¬ 7 ∣ q := fun h => h7m (h.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_odd : Odd q := hm_odd.of_dvd_nat ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩
  have hcop5q : Nat.Coprime (5 ^ b) q :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hq_not5).pow_left b
  have hq_pf : q.primeFactors = m.primeFactors.erase 5 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpq, _⟩
      refine ⟨?_, hp, hpq.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩, hm_ne⟩
      rintro rfl
      exact hq_not5 hpq
    · rintro ⟨hp5, hp, hpm, _⟩
      refine ⟨hp, ?_, hq_ne⟩
      rw [hmq] at hpm
      have hcop5p : Nat.Coprime p (5 ^ b) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hp5).pow_right b
      exact hcop5p.dvd_mul_left.mp hpm
  have h5_mem : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5m, hm_ne⟩
  have hq_card : q.primeFactors.card = 7 := by
    rw [hq_pf, Finset.card_erase_of_mem h5_mem, hm_card]
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by
    rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have h4m_lt : 4 * m < 3 * sigma m := by
    have hsig3a := two_mul_sigma_three_pow a
    have h1 : 4 * (3 ^ a * m) < (2 * sigma (3 ^ a)) * sigma m := by
      rw [← hnm]; linarith [hsig_n]
    have h2 : 2 * sigma (3 ^ a) < 3 ^ (a + 1) := by omega
    have h3 : (2 * sigma (3 ^ a)) * sigma m ≤ 3 ^ (a + 1) * sigma m :=
      Nat.mul_le_mul_right (sigma m) (le_of_lt h2)
    have h4 : 3 ^ a * (4 * m) < 3 ^ a * (3 * sigma m) := by
      have : 3 ^ (a + 1) = 3 ^ a * 3 := by rw [pow_succ]
      calc 3 ^ a * (4 * m) = 4 * (3 ^ a * m) := by ring
        _ < (2 * sigma (3 ^ a)) * sigma m := h1
        _ ≤ 3 ^ (a + 1) * sigma m := h3
        _ = 3 ^ a * (3 * sigma m) := by rw [this]; ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨3, hd_eq.symm⟩, ?_⟩
    have hpos3 : 0 < 3 ^ (a - 1) * m := Nat.mul_pos (pow_pos (by decide : 0 < 3) (a - 1)) hm_pos
    rw [← hd_eq]
    exact lt_mul_of_one_lt_right hpos3 (by decide)
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) :=
    sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  set excess := sigma n - 2 * n with hex_def
  have hsig_step : sigma (3 ^ a) = 3 * sigma (3 ^ (a - 1)) + 1 := by
    have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega : 1 ≤ a)
    conv_lhs => rw [← ha_sub]
    exact sigma_three_pow_succ (a - 1)
  have hex_lt_sigm : excess < sigma m := by
    have h1 : sigma n = 3 * (sigma (3 ^ (a - 1)) * sigma m) + sigma m := by
      rw [hsig_n, hsig_step]; ring
    have h2 : 3 * (sigma (3 ^ (a - 1)) * sigma m) < 3 * (2 * (3 ^ (a - 1) * m)) :=
      Nat.mul_lt_mul_of_pos_left hd_def (by decide)
    have h3 : 3 * (2 * (3 ^ (a - 1) * m)) = 2 * n := by
      calc 3 * (2 * (3 ^ (a - 1) * m)) = 2 * (3 ^ (a - 1) * m * 3) := by ring
        _ = 2 * n := by rw [hd_eq]
    rw [h3] at h2
    have h4 : sigma n < 2 * n + sigma m := by
      rw [h1]
      exact Nat.add_lt_add_right h2 (sigma m)
    exact Nat.sub_lt_left_of_lt_add hab_ineq.le h4
  have h2ex_lt_3m : 2 * excess < 3 * m := by
    have hd_num : 3280 * sigma m < 4374 * m := by
      have h1 : SIG3_PREV * sigma m < 2 * (P3_PREV * m) := by
        rw [← hsig3am_eq, ← h3am_eq]; exact hd_def
      have hS : SIG3_PREV = 3280 := rfl
      have hP : P3_PREV = 2187 := rfl
      rw [hS, hP] at h1
      omega
    omega
  have hex_lt_2m : excess < 2 * m := by omega
  -- Extract the 7 sorted primes of q: p1 < p2 < p3 < p4 < p5 < p6 < p7
  let L := q.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = 7 := by simp [L, Finset.length_sort, hq_card]
  have hL_sort : L.Pairwise (· < ·) := q.primeFactors.sortedLT_sort.pairwise
  have hL_mem : ∀ p ∈ L, p ∈ q.primeFactors := fun p hp => (Finset.mem_sort (· ≤ ·)).mp hp
  have hL_ge11 : ∀ p ∈ L, 11 ≤ p := by
    intro p hp
    have hpf := hL_mem p hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpf)
    have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hpf)
    have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hpf)
    have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hpf)
    have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
    have := hpr.two_le
    obtain ⟨t, ht⟩ := hpo
    omega
  have hL_prod_dvd : L.prod ∣ q := by
    have h1 : ∏ p ∈ q.primeFactors, p = L.prod := by
      simpa [L, Finset.sort_toFinset] using List.prod_toFinset id (q.primeFactors.sort_nodup (· ≤ ·))
    rw [← h1]
    have h2 : (∏ p ∈ q.primeFactors, p) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpos : 0 < q.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
      exact dvd_pow_self p hpos.ne'
    rw [← Nat.prod_primeFactors_pow_factorization hq_ne] at h2
    exact h2
  have hL_mem_iff : ∀ p, p ∈ q.primeFactors ↔ p ∈ L := fun p => (Finset.mem_sort (· ≤ ·)).symm
  rcases hL_eq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hL_eq] at hL_len; simp at hL_len; done)
  rw [hL_eq] at hL_sort hL_mem hL_ge11 hL_prod_dvd hL_mem_iff
  have hp1_ge : 11 ≤ p1 := hL_ge11 p1 (by simp)
  have hlt12 : p1 < p2 := (List.pairwise_cons.mp hL_sort).1 p2 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 p3 (by simp)
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).1 p4 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).1 p5 (by simp)
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).2).1 p6 (by simp)
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).2).2).1 p7 (by simp)
  have hp1_mem : p1 ∈ q.primeFactors := hL_mem p1 (by simp)
  have hp6_mem : p6 ∈ q.primeFactors := hL_mem p6 (by simp)
  have hp7_mem : p7 ∈ q.primeFactors := hL_mem p7 (by simp)
  have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
  have hp6_pr : p6.Prime := Nat.prime_of_mem_primeFactors hp6_mem
  have hp7_pr : p7.Prime := Nat.prime_of_mem_primeFactors hp7_mem
  have hp1_dvd_q : p1 ∣ q := Nat.dvd_of_mem_primeFactors hp1_mem
  have hp6_dvd_q : p6 ∣ q := Nat.dvd_of_mem_primeFactors hp6_mem
  have hp7_dvd_q : p7 ∣ q := Nat.dvd_of_mem_primeFactors hp7_mem
  have hp_prod_dvd : p1 * p2 * p3 * p4 * p5 * p6 * p7 ∣ q := by
    simpa [List.prod_cons, mul_assoc] using hL_prod_dvd
  have hq_le_max : 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) ≤ m := by
    rw [hmq]
    exact Nat.mul_le_mul_left (5 ^ b) (Nat.le_of_dvd hq_pos hp_prod_dvd)
  have hq_min_p1 : ∀ p ∈ q.primeFactors, p1 ≤ p := by
    intro p hp
    rw [hL_mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hq_max_p7 : ∀ p ∈ q.primeFactors, p ≤ p7 := by
    intro p hp
    rw [hL_mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Upper bound p1 ≤ 110 from 4 * m < 3 * sigma m
  have hp1_le : p1 ≤ 110 := by
    by_contra hgt
    have hp1_110 : 110 ≤ p1 := by omega
    have hsig5 : sigma (5 ^ b) * 4 < 5 ^ b * 5 := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 5)]
      exact sigPow_mul_pred_lt (by decide) (le_refl 5)
    have hsigq := sigma_prod_bound_q hq_ne (by omega) hq_min_p1
    rw [hq_card] at hsigq
    have hsigm : sigma m = sigma (5 ^ b) * sigma q := by
      rw [hmq, sigma_mul_of_coprime hcop5q]
    have h1 : sigma m * (4 * (p1 - 1) ^ 7) < m * (5 * p1 ^ 7) := by
      have hpos : 0 < q * p1 ^ 7 := Nat.mul_pos hq_pos (pow_pos (by omega) 7)
      have hmul : (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 7) < (5 ^ b * 5) * (q * p1 ^ 7) := by
        calc (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 7)
            ≤ (sigma (5 ^ b) * 4) * (q * p1 ^ 7) := Nat.mul_le_mul_left _ hsigq
          _ < (5 ^ b * 5) * (q * p1 ^ 7) := Nat.mul_lt_mul_of_pos_right hsig5 hpos
      rw [hsigm, hmq]
      calc sigma (5 ^ b) * sigma q * (4 * (p1 - 1) ^ 7)
          = (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 7) := by ring
        _ < (5 ^ b * 5) * (q * p1 ^ 7) := hmul
        _ = 5 ^ b * q * (5 * p1 ^ 7) := by ring
    have h2 : 16 * (p1 - 1) ^ 7 < 15 * p1 ^ 7 := by
      have h4p : 0 < 4 * (p1 - 1) ^ 7 := Nat.mul_pos (by decide) (pow_pos (by omega) 7)
      have h3 : m * (16 * (p1 - 1) ^ 7) < m * (15 * p1 ^ 7) := by
        calc m * (16 * (p1 - 1) ^ 7) = (4 * m) * (4 * (p1 - 1) ^ 7) := by ring
          _ < (3 * sigma m) * (4 * (p1 - 1) ^ 7) := Nat.mul_lt_mul_of_pos_right h4m_lt h4p
          _ = 3 * (sigma m * (4 * (p1 - 1) ^ 7)) := by ring
          _ < 3 * (m * (5 * p1 ^ 7)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = m * (15 * p1 ^ 7) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨t, ht⟩ : ∃ t, p1 = t + 110 := ⟨p1 - 110, by omega⟩
    have hsub : p1 - 1 = t + 109 := by omega
    rw [hsub, ht] at h2
    have hpoly : 15 * (t + 110) ^ 7 ≤ 16 * (t + 109) ^ 7 := by
      have hdiff : 16 * (t + 109) ^ 7 = 15 * (t + 110) ^ 7 +
          (1786943306704 + 1821307414192 * t + 96669988464 * t ^ 2 +
           2183320160 * t ^ 3 + 26441240 * t ^ 4 + 180516 * t ^ 5 + 658 * t ^ 6 + t ^ 7) := by ring
      omega
    omega
  -- Coprimality helpers for p1..p6 with p7 and p1..p5 with p6, p7
  have hcop_q_le5_p7 : Nat.Coprime (p1 * p2 * p3 * p4 * p5) p7 := by
    have hcp : ∀ r ∈ [p1, p2, p3, p4, p5], Nat.Coprime r p7 := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hL_mem _ (by simp))) hp7_pr).mpr (by omega)
    exact ((((hcp p1 (by simp)).mul_left (hcp p2 (by simp))).mul_left (hcp p3 (by simp))).mul_left (hcp p4 (by simp))).mul_left (hcp p5 (by simp))
  have hcop_q_le6_p7 : Nat.Coprime (p1 * p2 * p3 * p4 * p5 * p6) p7 :=
    hcop_q_le5_p7.mul_left ((Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega))
  have hcop_q_le5_p6 : Nat.Coprime (p1 * p2 * p3 * p4 * p5) p6 := by
    have hcp : ∀ r ∈ [p1, p2, p3, p4, p5], Nat.Coprime r p6 := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hL_mem _ (by simp))) hp6_pr).mpr (by omega)
    exact ((((hcp p1 (by simp)).mul_left (hcp p2 (by simp))).mul_left (hcp p3 (by simp))).mul_left (hcp p4 (by simp))).mul_left (hcp p5 (by simp))
  -- Split on 3 ∣ sigma m
  by_cases h3sig : 3 ∣ sigma m
  · -- BRANCH 1: 3 ∣ sigma m => Pure algebraic proof via covers_of_goodDiv_scaled!
    have h3_dvd_sig_n : 3 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h3sig _
    have h3_dvd_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3dvd 2
    have h3_dvd_ex : 3 ∣ excess := Nat.dvd_sub h3_dvd_sig_n h3_dvd_2n
    obtain ⟨k_ex, hk_ex⟩ := h3_dvd_ex
    set k0 := 4 * 3 ^ (a - 1) - 1 with hk0_def
    have hk0_eq : k0 = 8747 := by rw [hk0_def, h3am_eq]; norm_num [P3_PREV]
    have hp2_ge : 13 ≤ p2 := by
      have hp2_o : Odd p2 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p2 (by simp)))
      obtain ⟨t, ht⟩ := hp2_o; omega
    have hp3_ge : 17 ≤ p3 := by
      have hp3_p : p3.Prime := Nat.prime_of_mem_primeFactors (hL_mem p3 (by simp))
      have hp3_o : Odd p3 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p3 (by simp)))
      have hne15 : p3 ≠ 15 := by rintro rfl; norm_num at hp3_p
      obtain ⟨t, ht⟩ := hp3_o; omega
    have hp4_ge : 19 ≤ p4 := by
      have hp4_o : Odd p4 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p4 (by simp)))
      obtain ⟨t, ht⟩ := hp4_o; omega
    have hp5_ge : 23 ≤ p5 := by
      have hp5_p : p5.Prime := Nat.prime_of_mem_primeFactors (hL_mem p5 (by simp))
      have hp5_o : Odd p5 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p5 (by simp)))
      have hne21 : p5 ≠ 21 := by rintro rfl; norm_num at hp5_p
      obtain ⟨t, ht⟩ := hp5_o; omega
    have hp6_ge : 29 ≤ p6 := by
      have hp6_o : Odd p6 := hq_odd.of_dvd_nat hp6_dvd_q
      have hne25 : p6 ≠ 25 := by rintro rfl; norm_num at hp6_pr
      have hne27 : p6 ≠ 27 := by rintro rfl; norm_num at hp6_pr
      obtain ⟨t, ht⟩ := hp6_o; omega
    have h5b_ge5 : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
    have hd4_ge : 46189 ≤ p1 * p2 * p3 * p4 := by
      have h12 : 11 * 13 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge hp2_ge
      have h123 : 2431 ≤ p1 * p2 * p3 := le_trans (by norm_num) (Nat.mul_le_mul h12 hp3_ge)
      exact le_trans (by norm_num) (Nat.mul_le_mul h123 hp4_ge)
    have hd5_ge : 1062347 ≤ p1 * p2 * p3 * p4 * p5 :=
      le_trans (by norm_num) (Nat.mul_le_mul hd4_ge hp5_ge)
    have hd6_ge : 30808063 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
      le_trans (by norm_num) (Nat.mul_le_mul hd5_ge hp6_ge)
    have hp5_le_k0 : p5 ≤ k0 := by
      by_contra hgt
      have h567 : k0 * k0 * k0 < p5 * p6 * p7 :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
      have h1 : 5 * (46189 * (k0 * k0 * k0)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
        have hs1 : 46189 * (k0 * k0 * k0) < 46189 * (p5 * p6 * p7) :=
          Nat.mul_lt_mul_of_pos_left h567 (by decide)
        have hs2 : 46189 * (p5 * p6 * p7) ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := by
          have : p1 * p2 * p3 * p4 * p5 * p6 * p7 = (p1 * p2 * p3 * p4) * (p5 * p6 * p7) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hd4_ge
        calc 5 * (46189 * (k0 * k0 * k0)) < 5 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
              Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
          _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge5
      have hbig : MAX_M < 5 * (46189 * (k0 * k0 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
      omega
    have hp6_le_big : p6 ≤ 1062347 * k0 := by
      by_contra hgt
      have h67 : (1062347 * k0) * (1062347 * k0) < p6 * p7 := Nat.mul_lt_mul'' (by omega) (by omega)
      have h1 : 5 * (1062347 * ((1062347 * k0) * (1062347 * k0))) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
        have hs1 : 1062347 * ((1062347 * k0) * (1062347 * k0)) < 1062347 * (p6 * p7) :=
          Nat.mul_lt_mul_of_pos_left h67 (by decide)
        have hs2 : 1062347 * (p6 * p7) ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := by
          have : p1 * p2 * p3 * p4 * p5 * p6 * p7 = (p1 * p2 * p3 * p4 * p5) * (p6 * p7) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hd5_ge
        calc 5 * (1062347 * ((1062347 * k0) * (1062347 * k0))) < 5 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
              Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
          _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge5
      have hbig : MAX_M < 5 * (1062347 * ((1062347 * k0) * (1062347 * k0))) := by rw [hk0_eq]; norm_num [MAX_M]
      omega
    -- Write m = 5 * 5^r5 * Meven
    set r5 := (b - 1) % 2
    set b_ev := b - 1 - r5
    have hr5_le : r5 ≤ 1 := by omega
    have h5r5_le : 5 ^ r5 ≤ 5 := by interval_cases r5 <;> norm_num
    have hb_split : b = 1 + r5 + b_ev := by omega
    have hb_ev_even : Even b_ev := ⟨(b - 1) / 2, by omega⟩
    set Meven := 5 ^ b_ev * q
    have hMeven_pos : 0 < Meven := Nat.mul_pos (pow_pos (by decide : 0 < 5) b_ev) hq_pos
    have hm_Meven : m = 5 * 5 ^ r5 * Meven := by
      rw [hmq, hb_split, pow_add, pow_add, pow_one]; ring
    have hMeven_not3 : ¬ 3 ∣ Meven := fun h3 => hm_not3 (h3.trans ⟨5 * 5 ^ r5, by rw [mul_comm]; exact hm_Meven⟩)
    have hMeven_v5 : Meven.factorization 5 = b_ev := by
      rw [Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hq_not5, add_zero]
    have hMeven_pf : ∀ p ∈ Meven.primeFactors, p ≠ 5 → p ∈ q.primeFactors := by
      intro p hp hp5
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, hq_ne⟩
      have hcop : Nat.Coprime p (5 ^ b_ev) :=
        ((Nat.coprime_primes hp.1 (by decide : Nat.Prime 5)).mpr hp5).pow_right b_ev
      exact hcop.dvd_mul_left.mp hp.2.1
    have hdiv_proper : ∀ D, 0 < D → D ∣ Meven → D < Meven → ∀ z, z ∣ 3 ^ a * 5 * D → z ∈ n.properDivisors := by
      intro D hD_pos hDM hDlt z hzd
      rw [Nat.mem_properDivisors]
      have h5D_dvd : 5 * D ∣ m := by
        rw [hm_Meven]
        obtain ⟨k, hk⟩ := hDM
        exact ⟨5 ^ r5 * k, by rw [hk]; ring⟩
      have h5D_lt : 5 * D < m := by
        rw [hm_Meven]
        have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
        have h2 : 5 * D < 5 * Meven := Nat.mul_lt_mul_of_pos_left hDlt (by decide)
        have h3 : 5 * Meven ≤ 5 * 5 ^ r5 * Meven := by
          calc 5 * Meven = 5 * 1 * Meven := by ring
            _ ≤ 5 * 5 ^ r5 * Meven := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h1)
        omega
      refine ⟨hzd.trans (by rw [hnm]; calc 3 ^ a * 5 * D = 3 ^ a * (5 * D) := by ring
          _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ h5D_dvd), ?_⟩
      have hz_le : z ≤ 3 ^ a * 5 * D := Nat.le_of_dvd (Nat.mul_pos (by positivity) hD_pos) hzd
      have hlt : 3 ^ a * 5 * D < 3 ^ a * m := by
        rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h5D_lt (by positivity)
      rw [hnm]; omega
    have hp1_Meven : p1 ∣ Meven := hp1_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
    set D_target := Meven / p1
    have hMeven_Dt : Meven = p1 * D_target := (Nat.mul_div_cancel' hp1_Meven).symm
    have hDt_pos : 0 < D_target := by
      by_contra h0; have : D_target = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hMeven_Dt; omega
    have hDt_lt : D_target < Meven := by rw [hMeven_Dt]; exact lt_mul_of_one_lt_left hDt_pos (by omega)
    have hDt_dvd : D_target ∣ Meven := ⟨p1, by rw [mul_comm]; exact hMeven_Dt⟩
    have hm_le_Dt : m ≤ 2750 * D_target := by
      rw [hm_Meven, hMeven_Dt]
      have h1 : 5 * 5 ^ r5 * p1 ≤ 2750 :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 5 h5r5_le) hp1_le).trans (by norm_num)
      calc 5 * 5 ^ r5 * (p1 * D_target) = (5 * 5 ^ r5 * p1) * D_target := by ring
        _ ≤ 2750 * D_target := Nat.mul_le_mul_right D_target h1
    have hk_ex_le_Dt : k_ex ≤ D_target * k0 := by
      have h1 : 3 * k_ex < 2 * m := by omega
      have h2 : 2 * m ≤ 5500 * D_target := by omega
      have h3 : 5500 * D_target ≤ 3 * (D_target * k0) := by rw [hk0_eq]; omega
      omega
    have hk25 : 25 ≤ 4 * 3 ^ (a - 1) - 1 := by rw [← hk0_def, hk0_eq]; decide
    -- Split on p7 ≤ k0 vs k0 < p7
    by_cases hp7_k0 : p7 ≤ k0
    · have hDt_not3 : ¬ 3 ∣ D_target := fun h => hMeven_not3 (h.trans hDt_dvd)
      have hDt_ev5 : Even (D_target.factorization 5) := by
        have hfac : Meven.factorization 5 = D_target.factorization 5 := by
          rw [hMeven_Dt, Nat.factorization_mul (by omega) hDt_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
            zero_add]
        rw [← hfac, hMeven_v5]; exact hb_ev_even
      have hDt_pf : ∀ p ∈ D_target.primeFactors, p ≠ 5 → p ≤ k0 := by
        intro p hp hp5
        have hpM : p ∈ Meven.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans hDt_dvd, hMeven_pos.ne'⟩
        exact (hq_max_p7 p (hMeven_pf p hpM hp5)).trans hp7_k0
      obtain ⟨A, hA_dvd, hA_cov⟩ := covers_of_goodDiv (by omega : 1 ≤ a) hk25 D_target
        ⟨hDt_pos, hDt_not3, hDt_ev5, hDt_pf⟩
      obtain ⟨s, hs_sub, hs_sum⟩ := hA_cov k_ex hk_ex_le_Dt
      have hA_prop : A ⊆ n.properDivisors := fun z hz => hdiv_proper D_target hDt_pos hDt_dvd hDt_lt z (hA_dvd z hz)
      exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA_prop) (by omega) hab_ineq
    · -- k0 < p7: split on p6 ≤ k0 vs k0 < p6
      have hp7_gt : k0 < p7 := by omega
      by_cases hp6_k0 : p6 ≤ k0
      · -- Subcase 1b: p6 ≤ k0 < p7 (handles ANY exponent e7 ≥ 1 via P7 = p7 ^ v_{p7}(q))
        set e7 := q.factorization p7
        have he7_pos : 0 < e7 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp7_mem))
        set P7 := p7 ^ e7
        have hP7_pos : 0 < P7 := pow_pos hp7_pr.pos e7
        have hp7_dvd_P7 : p7 ∣ P7 := dvd_pow_self p7 he7_pos.ne'
        have hP7_gt1 : 1 < P7 := by have : p7 ≤ P7 := Nat.le_of_dvd hP7_pos hp7_dvd_P7; omega
        have hP7_dvd_q : P7 ∣ q := Nat.ordProj_dvd q p7
        set q_no7 := q / P7
        have hq_P7 : q = P7 * q_no7 := (Nat.mul_div_cancel' hP7_dvd_q).symm
        have hqno7_not7 : ¬ p7 ∣ q_no7 := Nat.not_dvd_ordCompl hp7_pr hq_ne
        set M_no7 := 5 ^ b_ev * q_no7
        have hMeven_no7 : Meven = P7 * M_no7 := by
          dsimp [Meven, M_no7]; rw [hq_P7]; ring
        have hMno7_pos : 0 < M_no7 := by
          by_contra h0; have : M_no7 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hMeven_no7; omega
        have hMno7_lt : M_no7 < Meven := by rw [hMeven_no7]; exact lt_mul_of_one_lt_left hMno7_pos hP7_gt1
        have hMno7_dvd : M_no7 ∣ Meven := ⟨P7, by rw [mul_comm]; exact hMeven_no7⟩
        have hMno7_not7 : ¬ p7 ∣ M_no7 := by
          intro h7M
          have hcop : Nat.Coprime p7 (5 ^ b_ev) :=
            ((Nat.coprime_primes hp7_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow_right b_ev
          exact hqno7_not7 (hcop.dvd_mul_left.mp h7M)
        have hMno7_not3 : ¬ 3 ∣ M_no7 := fun h => hMeven_not3 (h.trans hMno7_dvd)
        have hMno7_v5 : M_no7.factorization 5 = b_ev := by
          have hP7_not5 : ¬ 5 ∣ P7 := by
            intro h5
            have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp7_pr).mp ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
            omega
          have hfac : Meven.factorization 5 = M_no7.factorization 5 := by
            rw [hMeven_no7, Nat.factorization_mul hP7_pos.ne' hMno7_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hP7_not5, zero_add]
          rw [← hfac, hMeven_v5]
        have hd6_dvd_q : p1 * p2 * p3 * p4 * p5 * p6 ∣ q := (dvd_mul_right _ p7).trans hp_prod_dvd
        have hcop_d6_P7 : Nat.Coprime (p1 * p2 * p3 * p4 * p5 * p6) P7 := hcop_q_le6_p7.pow_right e7
        have hMno7_ge : 30808063 ≤ M_no7 := by
          have hd6_qno7 : p1 * p2 * p3 * p4 * p5 * p6 ∣ q_no7 := by
            rw [hq_P7] at hd6_dvd_q
            exact hcop_d6_P7.dvd_mul_left.mp hd6_dvd_q
          have hd6_M : p1 * p2 * p3 * p4 * p5 * p6 ∣ M_no7 := hd6_qno7.trans (dvd_mul_left q_no7 (5 ^ b_ev))
          exact hd6_ge.trans (Nat.le_of_dvd hMno7_pos hd6_M)
        have hP7_le_big : P7 ≤ 30808063 * k0 := by
          by_contra hgt
          have hfull : (p1 * p2 * p3 * p4 * p5 * p6) * P7 ∣ q :=
            hcop_d6_P7.mul_dvd_of_dvd_of_dvd hd6_dvd_q hP7_dvd_q
          have hle_m : 5 ^ b * ((p1 * p2 * p3 * p4 * p5 * p6) * P7) ≤ m := by
            rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hfull)
          have h1 : 5 * (30808063 * (30808063 * k0)) < 5 ^ b * ((p1 * p2 * p3 * p4 * p5 * p6) * P7) := by
            have hs1 : 30808063 * (30808063 * k0) < 30808063 * P7 :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            have hs2 : 30808063 * P7 ≤ (p1 * p2 * p3 * p4 * p5 * p6) * P7 := Nat.mul_le_mul_right P7 hd6_ge
            calc 5 * (30808063 * (30808063 * k0)) < 5 * ((p1 * p2 * p3 * p4 * p5 * p6) * P7) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * ((p1 * p2 * p3 * p4 * p5 * p6) * P7) := Nat.mul_le_mul_right _ h5b_ge5
          have hbig : MAX_M < 5 * (30808063 * (30808063 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
          omega
        have hp1_no7 : p1 ∣ M_no7 := by
          have hcop : Nat.Coprime p1 P7 := ((Nat.coprime_primes hp1_pr hp7_pr).mpr (by omega)).pow_right e7
          rw [hMeven_no7] at hp1_Meven
          exact hcop.dvd_mul_left.mp hp1_Meven
        set D_no71 := M_no7 / p1
        have hMno7_1 : M_no7 = p1 * D_no71 := (Nat.mul_div_cancel' hp1_no7).symm
        have hDt_eq_7 : D_target = P7 * D_no71 := by
          have h1 : p1 * D_target = p1 * (P7 * D_no71) := by
            calc p1 * D_target = Meven := hMeven_Dt.symm
              _ = P7 * M_no7 := hMeven_no7
              _ = P7 * (p1 * D_no71) := by rw [hMno7_1]
              _ = p1 * (P7 * D_no71) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have hDno71_pos : 0 < D_no71 := by
          by_contra h0; have : D_no71 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hMno7_1; omega
        have hDno71_not3 : ¬ 3 ∣ D_no71 := fun h => hMno7_not3 (h.trans ⟨p1, by rw [mul_comm]; exact hMno7_1⟩)
        have hDno71_ev5 : Even (D_no71.factorization 5) := by
          have hfac : M_no7.factorization 5 = D_no71.factorization 5 := by
            rw [hMno7_1, Nat.factorization_mul (by omega) hDno71_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => by
                have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
              zero_add]
          rw [← hfac, hMno7_v5]; exact hb_ev_even
        have hMno7_pf : ∀ p ∈ M_no7.primeFactors, p ≠ 5 → p ≤ k0 := by
          intro p hp hp5
          have hpM : p ∈ Meven.primeFactors := by
            rw [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, hp.2.1.trans hMno7_dvd, hMeven_pos.ne'⟩
          have hpq := hMeven_pf p hpM hp5
          have hp_ne7 : p ≠ p7 := fun h => hMno7_not7 (h ▸ Nat.dvd_of_mem_primeFactors hp)
          rw [hL_mem_iff] at hpq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
          rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hDno71_pf : ∀ p ∈ D_no71.primeFactors, p ≠ 5 → p ≤ k0 := by
          intro p hp hp5
          apply hMno7_pf p _ hp5
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hMno7_1⟩, hMno7_pos.ne'⟩
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := covers_of_goodDiv (by omega : 1 ≤ a) hk25 M_no7
          ⟨hMno7_pos, hMno7_not3, by rw [hMno7_v5]; exact hb_ev_even, hMno7_pf⟩
        have hA0_ndvdP7 : ∀ z ∈ A0, ¬ P7 ∣ z := by
          intro z hz hP7z
          have h7z : p7 ∣ z := hp7_dvd_P7.trans hP7z
          have h1 : p7 ∣ 3 ^ a * 5 * M_no7 := h7z.trans (hA0_dvd z hz)
          rcases hp7_pr.dvd_mul.mp h1 with h35 | h7M
          · rcases hp7_pr.dvd_mul.mp h35 with h3a | h5p
            · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 3)).mp (hp7_pr.dvd_of_dvd_pow h3a); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 5)).mp h5p; omega
          · exact hMno7_not7 h7M
        have hP7_ov : P7 ≤ M_no7 * k0 + 1 := by
          have : 30808063 * k0 ≤ M_no7 * k0 := Nat.mul_le_mul_right k0 hMno7_ge
          omega
        obtain ⟨A1, _, hA1_prop, hA1_cov⟩ := covers_of_goodDiv_scaled (by omega : 1 ≤ a) hP7_pos hk25
          hA0_cov hA0_ndvdP7 hP7_ov D_no71 ⟨hDno71_pos, hDno71_not3, hDno71_ev5, hDno71_pf⟩
        rw [← hDt_eq_7] at hA1_prop hA1_cov
        obtain ⟨s, hs_sub, hs_sum⟩ := hA1_cov k_ex hk_ex_le_Dt
        have hA1_proper : A1 ⊆ n.properDivisors := by
          intro z hz
          rcases hA1_prop z hz with hz0 | ⟨_, hzd⟩
          · exact hdiv_proper M_no7 hMno7_pos hMno7_dvd hMno7_lt z (hA0_dvd z hz0)
          · exact hdiv_proper D_target hDt_pos hDt_dvd hDt_lt z hzd
        exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA1_proper) (by omega) hab_ineq
      · -- Subcase 1c: k0 < p6 < p7 => both e6 = 1 and e7 = 1!
        have hp6_gt : k0 < p6 := by omega
        have hd5_q : p1 * p2 * p3 * p4 * p5 ∣ q :=
          ((dvd_mul_right _ p6).trans (dvd_mul_right _ p7)).trans hp_prod_dvd
        have hq_fac7 : q.factorization p7 = 1 := by
          have hpos : 0 < q.factorization p7 :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp7_mem))
          by_contra hne1
          have hge2 : 2 ≤ q.factorization p7 := by omega
          have hcop67 : Nat.Coprime p6 (p7 ^ 2) := ((Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)).pow_right 2
          have hd67 : p6 * p7 ^ 2 ∣ q :=
            hcop67.mul_dvd_of_dvd_of_dvd hp6_dvd_q ((Nat.pow_dvd_pow p7 hge2).trans (Nat.ordProj_dvd q p7))
          have hcop5_67 : Nat.Coprime (p1 * p2 * p3 * p4 * p5) (p6 * p7 ^ 2) :=
            hcop_q_le5_p6.mul_right (hcop_q_le5_p7.pow_right 2)
          have hfull : (p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2) ∣ q :=
            hcop5_67.mul_dvd_of_dvd_of_dvd hd5_q hd67
          have hle_m : 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2)) ≤ m := by
            rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hfull)
          have hk3 : k0 * k0 * k0 < p6 * p7 ^ 2 := by
            rw [pow_two]; exact Nat.mul_lt_mul'' hp6_gt (Nat.mul_lt_mul'' hp7_gt hp7_gt) |>.trans_eq' (by ring)
          have h1 : 5 * (1062347 * (k0 * k0 * k0)) < 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2)) := by
            have hs1 : 1062347 * (k0 * k0 * k0) < 1062347 * (p6 * p7 ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hk3 (by decide)
            have hs2 : 1062347 * (p6 * p7 ^ 2) ≤ (p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2) :=
              Nat.mul_le_mul_right _ hd5_ge
            calc 5 * (1062347 * (k0 * k0 * k0)) < 5 * ((p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2)) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 * p7 ^ 2)) := Nat.mul_le_mul_right _ h5b_ge5
          have hbig : MAX_M < 5 * (1062347 * (k0 * k0 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
          omega
        have hq_fac6 : q.factorization p6 = 1 := by
          have hpos : 0 < q.factorization p6 :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp6_mem))
          by_contra hne1
          have hge2 : 2 ≤ q.factorization p6 := by omega
          have hcop67 : Nat.Coprime (p6 ^ 2) p7 := ((Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)).pow_left 2
          have hd67 : p6 ^ 2 * p7 ∣ q :=
            hcop67.mul_dvd_of_dvd_of_dvd ((Nat.pow_dvd_pow p6 hge2).trans (Nat.ordProj_dvd q p6)) hp7_dvd_q
          have hcop5_67 : Nat.Coprime (p1 * p2 * p3 * p4 * p5) (p6 ^ 2 * p7) :=
            (hcop_q_le5_p6.pow_right 2).mul_right hcop_q_le5_p7
          have hfull : (p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7) ∣ q :=
            hcop5_67.mul_dvd_of_dvd_of_dvd hd5_q hd67
          have hle_m : 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) ≤ m := by
            rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hfull)
          have hk3 : k0 * k0 * k0 < p6 ^ 2 * p7 := by
            rw [pow_two]; exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hp6_gt hp6_gt) hp7_gt
          have h1 : 5 * (1062347 * (k0 * k0 * k0)) < 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) := by
            have hs1 : 1062347 * (k0 * k0 * k0) < 1062347 * (p6 ^ 2 * p7) :=
              Nat.mul_lt_mul_of_pos_left hk3 (by decide)
            have hs2 : 1062347 * (p6 ^ 2 * p7) ≤ (p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7) :=
              Nat.mul_le_mul_right _ hd5_ge
            calc 5 * (1062347 * (k0 * k0 * k0)) < 5 * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) := Nat.mul_le_mul_right _ h5b_ge5
          have hbig : MAX_M < 5 * (1062347 * (k0 * k0 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
          omega
        have hp7_le_big : p7 ≤ 30808063 * k0 := by
          by_contra hgt
          have h1 : 5 * (30808063 * (30808063 * k0)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
            have hs1 : 30808063 * (30808063 * k0) < 30808063 * p7 :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            have hs2 : 30808063 * p7 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := Nat.mul_le_mul_right p7 hd6_ge
            calc 5 * (30808063 * (30808063 * k0)) < 5 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge5
          have hbig : MAX_M < 5 * (30808063 * (30808063 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
          omega
        have hp7_Meven : p7 ∣ Meven := hp7_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
        set M_no7 := Meven / p7
        have hMeven_no7 : Meven = p7 * M_no7 := (Nat.mul_div_cancel' hp7_Meven).symm
        have hMno7_pos : 0 < M_no7 := by
          by_contra h0; have : M_no7 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hMeven_no7; omega
        have hMno7_lt : M_no7 < Meven := by rw [hMeven_no7]; exact lt_mul_of_one_lt_left hMno7_pos (by omega)
        have hMno7_dvd : M_no7 ∣ Meven := ⟨p7, by rw [mul_comm]; exact hMeven_no7⟩
        have hMno7_not7 : ¬ p7 ∣ M_no7 := by
          intro h7
          have hp7_sq_M : p7 ^ 2 ∣ Meven := by rw [hMeven_no7, pow_two]; exact Nat.mul_dvd_mul_left p7 h7
          have hcop : Nat.Coprime (p7 ^ 2) (5 ^ b_ev) :=
            ((Nat.coprime_primes hp7_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow _ _
          have h2le : 2 ≤ q.factorization p7 := (hp7_pr.pow_dvd_iff_le_factorization hq_ne).mp (hcop.dvd_mul_left.mp hp7_sq_M)
          omega
        have hMno7_not3 : ¬ 3 ∣ M_no7 := fun h => hMeven_not3 (h.trans hMno7_dvd)
        have hMno7_v5 : M_no7.factorization 5 = b_ev := by
          have hfac : Meven.factorization 5 = M_no7.factorization 5 := by
            rw [hMeven_no7, Nat.factorization_mul (by omega) hMno7_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => by
                have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp7_pr).mp h; omega),
              zero_add]
          rw [← hfac, hMeven_v5]
        have hMno7_ge : 30808063 ≤ M_no7 := by
          have hd6_M : p1 * p2 * p3 * p4 * p5 * p6 ∣ M_no7 := by
            have hd6_Meven : p1 * p2 * p3 * p4 * p5 * p6 ∣ Meven :=
              ((dvd_mul_right _ p7).trans hp_prod_dvd).trans (dvd_mul_left q (5 ^ b_ev))
            rw [hMeven_no7] at hd6_Meven
            exact hcop_q_le6_p7.dvd_mul_left.mp hd6_Meven
          exact hd6_ge.trans (Nat.le_of_dvd hMno7_pos hd6_M)
        have hp6_no7 : p6 ∣ M_no7 := by
          have hcop : Nat.Coprime p6 p7 := (Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)
          have hp6_M : p6 ∣ Meven := hp6_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
          rw [hMeven_no7] at hp6_M
          exact hcop.dvd_mul_left.mp hp6_M
        set D0 := M_no7 / p6
        have hMno7_D0 : M_no7 = p6 * D0 := (Nat.mul_div_cancel' hp6_no7).symm
        have hD0_pos : 0 < D0 := by
          by_contra h0; have : D0 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hMno7_D0; omega
        have hD0_not6 : ¬ p6 ∣ D0 := by
          intro h6
          have hp6_sq_M : p6 ^ 2 ∣ Meven := by
            rw [hMeven_no7, hMno7_D0, pow_two]
            obtain ⟨k, hk⟩ := h6
            exact ⟨p7 * k, by rw [hk]; ring⟩
          have hcop : Nat.Coprime (p6 ^ 2) (5 ^ b_ev) :=
            ((Nat.coprime_primes hp6_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow _ _
          have h2le : 2 ≤ q.factorization p6 := (hp6_pr.pow_dvd_iff_le_factorization hq_ne).mp (hcop.dvd_mul_left.mp hp6_sq_M)
          omega
        have hD0_not7 : ¬ p7 ∣ D0 := fun h7 => hMno7_not7 (h7.trans ⟨p6, by rw [mul_comm]; exact hMno7_D0⟩)
        have hD0_dvd_M : D0 ∣ Meven := dvd_trans ⟨p6, by rw [mul_comm]; exact hMno7_D0⟩ hMno7_dvd
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hMeven_not3 (h.trans hD0_dvd_M)
        have hD0_ev5 : Even (D0.factorization 5) := by
          have hfac : M_no7.factorization 5 = D0.factorization 5 := by
            rw [hMno7_D0, Nat.factorization_mul (by omega) hD0_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => by
                have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp6_pr).mp h; omega),
              zero_add]
          rw [← hfac, hMno7_v5]; exact hb_ev_even
        have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ k0 := by
          intro p hp hp5
          have hpM : p ∈ Meven.primeFactors := by
            rw [Nat.mem_primeFactors] at hp ⊢; exact ⟨hp.1, hp.2.1.trans hD0_dvd_M, hMeven_pos.ne'⟩
          have hpq := hMeven_pf p hpM hp5
          have hp_ne6 : p ≠ p6 := fun h => hD0_not6 (h ▸ Nat.dvd_of_mem_primeFactors hp)
          have hp_ne7 : p ≠ p7 := fun h => hD0_not7 (h ▸ Nat.dvd_of_mem_primeFactors hp)
          rw [hL_mem_iff] at hpq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
          rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hD0_ge : 1062347 ≤ D0 := by
          have hd5_Mno7 : p1 * p2 * p3 * p4 * p5 ∣ M_no7 := by
            have hd5_M : p1 * p2 * p3 * p4 * p5 ∣ Meven := hd5_q.trans (dvd_mul_left q (5 ^ b_ev))
            rw [hMeven_no7] at hd5_M
            exact hcop_q_le5_p7.dvd_mul_left.mp hd5_M
          rw [hMno7_D0] at hd5_Mno7
          exact hd5_ge.trans (Nat.le_of_dvd hD0_pos (hcop_q_le5_p6.dvd_mul_left.mp hd5_Mno7))
        have hp1_D0 : p1 ∣ D0 := by
          have hp1_no7 : p1 ∣ M_no7 := by
            have hcop : Nat.Coprime p1 p7 := (Nat.coprime_primes hp1_pr hp7_pr).mpr (by omega)
            rw [hMeven_no7] at hp1_Meven; exact hcop.dvd_mul_left.mp hp1_Meven
          have hcop : Nat.Coprime p1 p6 := (Nat.coprime_primes hp1_pr hp6_pr).mpr (by omega)
          rw [hMno7_D0] at hp1_no7
          exact hcop.dvd_mul_left.mp hp1_no7
        set D01 := D0 / p1
        have hD0_1 : D0 = p1 * D01 := (Nat.mul_div_cancel' hp1_D0).symm
        have hDt_eq_67 : D_target = (p6 * p7) * D01 := by
          have h1 : p1 * D_target = p1 * ((p6 * p7) * D01) := by
            calc p1 * D_target = Meven := hMeven_Dt.symm
              _ = p7 * M_no7 := hMeven_no7
              _ = p7 * (p6 * D0) := by rw [hMno7_D0]
              _ = p7 * (p6 * (p1 * D01)) := by rw [hD0_1]
              _ = p1 * ((p6 * p7) * D01) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have hD01_pos : 0 < D01 := by
          by_contra h0; have : D01 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hD0_1; omega
        have hD01_good : GoodDiv k0 D01 := by
          refine ⟨hD01_pos, fun h => hD0_not3 (h.trans ⟨p1, by rw [mul_comm]; exact hD0_1⟩), ?_, ?_⟩
          · have hfac : D0.factorization 5 = D01.factorization 5 := by
              rw [hD0_1, Nat.factorization_mul (by omega) hD01_pos.ne', Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd (fun h => by
                  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
                zero_add]
            rw [← hfac]; exact hD0_ev5
          · intro p hp hp5
            apply hD0_pf p _ hp5
            rw [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hD0_1⟩, hD0_pos.ne'⟩
        have hD0_good : GoodDiv k0 D0 := ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
        -- Step 1: A0 on D0
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := covers_of_goodDiv (by omega : 1 ≤ a) hk25 D0 hD0_good
        have hA0_ndvd6 : ∀ z ∈ A0, ¬ p6 ∣ z := by
          intro z hz h6z
          have h1 : p6 ∣ 3 ^ a * 5 * D0 := h6z.trans (hA0_dvd z hz)
          rcases hp6_pr.dvd_mul.mp h1 with h35 | h6D
          · rcases hp6_pr.dvd_mul.mp h35 with h3a | h5p
            · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 3)).mp (hp6_pr.dvd_of_dvd_pow h3a); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 5)).mp h5p; omega
          · exact hD0_not6 h6D
        have hp6_ov : p6 ≤ D0 * k0 + 1 := by
          have : 1062347 * k0 ≤ D0 * k0 := Nat.mul_le_mul_right k0 hD0_ge
          omega
        -- Step 2: A1 on p6 * D0 (= M_no7)
        obtain ⟨A1, _, hA1_prop, hA1_cov⟩ := covers_of_goodDiv_scaled (by omega : 1 ≤ a) (by omega : 0 < p6) hk25
          hA0_cov hA0_ndvd6 hp6_ov D0 hD0_good
        have hA1_dvd : ∀ z ∈ A1, z ∣ 3 ^ a * 5 * M_no7 := by
          intro z hz
          rcases hA1_prop z hz with hz0 | ⟨_, hzd⟩
          · exact (hA0_dvd z hz0).trans (Nat.mul_dvd_mul_left _ ⟨p6, by rw [mul_comm]; exact hMno7_D0⟩)
          · rwa [← hMno7_D0] at hzd
        have hA1_ndvd7 : ∀ z ∈ A1, ¬ p7 ∣ z := by
          intro z hz h7z
          have h1 : p7 ∣ 3 ^ a * 5 * M_no7 := h7z.trans (hA1_dvd z hz)
          rcases hp7_pr.dvd_mul.mp h1 with h35 | h7M
          · rcases hp7_pr.dvd_mul.mp h35 with h3a | h5p
            · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 3)).mp (hp7_pr.dvd_of_dvd_pow h3a); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 5)).mp h5p; omega
          · exact hMno7_not7 h7M
        have hp7_ov : p7 ≤ p6 * D0 * k0 + 1 := by
          have : 30808063 * k0 ≤ p6 * D0 * k0 := by rw [← hMno7_D0]; exact Nat.mul_le_mul_right k0 hMno7_ge
          omega
        -- Step 3: A2 on p7 * D0 (= Meven / p6)
        obtain ⟨A2, _, hA2_prop, hA2_cov⟩ := covers_of_goodDiv_scaled (by omega : 1 ≤ a) (by omega : 0 < p7) hk25
          hA1_cov hA1_ndvd7 hp7_ov D0 hD0_good
        have hA2_ndvd67 : ∀ z ∈ A2, ¬ p6 * p7 ∣ z := by
          intro z hz h67z
          rcases hA2_prop z hz with hz1 | ⟨_, hzd⟩
          · exact hA1_ndvd7 z hz1 ((dvd_mul_left p7 p6).trans h67z)
          · have h6z : p6 ∣ 3 ^ a * 5 * (p7 * D0) := ((dvd_mul_right p6 p7).trans h67z).trans hzd
            rcases hp6_pr.dvd_mul.mp h6z with h35 | h67D
            · rcases hp6_pr.dvd_mul.mp h35 with h3a | h5p
              · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 3)).mp (hp6_pr.dvd_of_dvd_pow h3a); omega
              · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 5)).mp h5p; omega
            · rcases hp6_pr.dvd_mul.mp h67D with h67 | h6D
              · have := (Nat.prime_dvd_prime_iff_eq hp6_pr hp7_pr).mp h67; omega
              · exact hD0_not6 h6D
        have hp67_ov : p6 * p7 ≤ p7 * D0 * k0 + 1 := by
          have h1 : p6 ≤ D0 * k0 := by
            have : 1062347 * k0 ≤ D0 * k0 := Nat.mul_le_mul_right k0 hD0_ge
            omega
          have h2 : p6 * p7 ≤ (D0 * k0) * p7 := Nat.mul_le_mul_right p7 h1
          have h3 : (D0 * k0) * p7 = p7 * D0 * k0 := by ring
          omega
        -- Step 4: A3 on (p6 * p7) * D01 (= D_target)
        obtain ⟨A3, _, hA3_prop, hA3_cov⟩ := covers_of_goodDiv_scaled (by omega : 1 ≤ a) (Nat.mul_pos (by omega) (by omega) : 0 < p6 * p7) hk25
          hA2_cov hA2_ndvd67 hp67_ov D01 hD01_good
        rw [← hDt_eq_67] at hA3_prop hA3_cov
        obtain ⟨s, hs_sub, hs_sum⟩ := hA3_cov k_ex hk_ex_le_Dt
        have hMno6_dvd : p7 * D0 ∣ Meven := ⟨p6, by rw [hMeven_no7, hMno7_D0]; ring⟩
        have hMno6_lt : p7 * D0 < Meven := by
          have h1 : p7 * D0 * p6 = Meven := by rw [hMeven_no7, hMno7_D0]; ring
          rw [← h1]; exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hD0_pos) (by omega)
        have hA3_proper : A3 ⊆ n.properDivisors := by
          intro z hz
          rcases hA3_prop z hz with hz2 | ⟨_, hzd⟩
          · rcases hA2_prop z hz2 with hz1 | ⟨_, hzd2⟩
            · exact hdiv_proper M_no7 hMno7_pos hMno7_dvd hMno7_lt z (hA1_dvd z hz1)
            · exact hdiv_proper (p7 * D0) (Nat.mul_pos (by omega) hD0_pos) hMno6_dvd hMno6_lt z hzd2
          · exact hdiv_proper D_target hDt_pos hDt_dvd hDt_lt z hzd
        exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA3_proper) (by omega) hab_ineq
  · -- BRANCH 2: ¬ 3 ∣ sigma m
    have hmod2_ev : ∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p) := by
      intro p hp hpm3
      rw [← Nat.not_odd_iff_even]
      intro hodd_e
      have h3p : 3 ∣ sigma (p ^ m.factorization p) := by
        rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp)]
        exact three_dvd_sigPow_of_mod_two_odd hpm3 hodd_e
      exact h3sig (h3p.trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
    have hb_ev : Even b := hmod2_ev 5 h5_mem (by decide)
    have hb_ge2 : 2 ≤ b := by obtain ⟨t, ht⟩ := hb_ev; omega
    have hq_not11 : ¬ 11 ∣ q := by
      intro h11
      have hdvd_n : 3 ^ 8 * 5 ^ 2 * 11 ∣ n := by
        rw [hnm, ha8, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 8 * 5 ^ 2 * 11 = 3 ^ 8 * (5 ^ 2 * 11) := by ring
          _ ∣ 3 ^ 8 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h11)
      have hlt_n : 3 ^ 8 * 5 ^ 2 * 11 < n := by
        have hne_eq : 3 ^ 8 * 5 ^ 2 * 11 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 8 * 5 ^ 2 * 11).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 8 * 5 ^ 2 * 11).primeFactors ⊆ {3, 5, 11} := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h11p
              · rcases hp.1.dvd_mul.mp h12 with h3p | h5p
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 3)).mp (hp.1.dvd_of_dvd_pow h3p)
                  simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 5)).mp (hp.1.dvd_of_dvd_pow h5p)
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 11)).mp h11p
                simp [this]
            exact (Finset.card_le_card hsub).trans (by decide)
          rw [heq] at hcard_small; omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef11 : sigma (3 ^ 8 * 5 ^ 2 * 11) < 2 * (3 ^ 8 * 5 ^ 2 * 11) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 8) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 8 * 5 ^ 2) 11 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 8).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_8, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
        show (11 : ℕ) = 11 ^ 1 by norm_num, sigma_prime_pow_eq (by decide : Nat.Prime 11) 1,
        sigPow_two, sigPow_one] at hdef11
      norm_num [SIG3] at hdef11
    have hq_not13 : ¬ 13 ∣ q := by
      intro h13
      have hdvd_n : 3 ^ 8 * 5 ^ 2 * 13 ∣ n := by
        rw [hnm, ha8, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 8 * 5 ^ 2 * 13 = 3 ^ 8 * (5 ^ 2 * 13) := by ring
          _ ∣ 3 ^ 8 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h13)
      have hlt_n : 3 ^ 8 * 5 ^ 2 * 13 < n := by
        have hne_eq : 3 ^ 8 * 5 ^ 2 * 13 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 8 * 5 ^ 2 * 13).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 8 * 5 ^ 2 * 13).primeFactors ⊆ {3, 5, 13} := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h13p
              · rcases hp.1.dvd_mul.mp h12 with h3p | h5p
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 3)).mp (hp.1.dvd_of_dvd_pow h3p)
                  simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 5)).mp (hp.1.dvd_of_dvd_pow h5p)
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 13)).mp h13p
                simp [this]
            exact (Finset.card_le_card hsub).trans (by decide)
          rw [heq] at hcard_small; omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef13 : sigma (3 ^ 8 * 5 ^ 2 * 13) < 2 * (3 ^ 8 * 5 ^ 2 * 13) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 8) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 8 * 5 ^ 2) 13 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 8).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_8, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
        show (13 : ℕ) = 13 ^ 1 by norm_num, sigma_prime_pow_eq (by decide : Nat.Prime 13) 1,
        sigPow_two, sigPow_one] at hdef13
      norm_num [SIG3] at hdef13
    have hq_ge17 : ∀ p ∈ q.primeFactors, 17 ≤ p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hp)
      have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
      have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
      have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
      have hne11 : p ≠ 11 := by rintro rfl; exact hq_not11 (Nat.dvd_of_mem_primeFactors hp)
      have hne13 : p ≠ 13 := by rintro rfl; exact hq_not13 (Nat.dvd_of_mem_primeFactors hp)
      have hne15 : p ≠ 15 := by rintro rfl; norm_num at hpr
      have := hpr.two_le
      obtain ⟨t, ht⟩ := hpo
      omega
    have hp1_17 : 17 ≤ p1 := hq_ge17 p1 hp1_mem
    have hp2_19 : 19 ≤ p2 := by
      have hp2_o : Odd p2 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p2 (by simp)))
      obtain ⟨t, ht⟩ := hp2_o; omega
    have hp3_23 : 23 ≤ p3 := by
      have hp3_p : p3.Prime := Nat.prime_of_mem_primeFactors (hL_mem p3 (by simp))
      have hp3_o : Odd p3 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p3 (by simp)))
      have hne21 : p3 ≠ 21 := by rintro rfl; norm_num at hp3_p
      obtain ⟨t, ht⟩ := hp3_o; omega
    have hp4_29 : 29 ≤ p4 := by
      have hp4_p : p4.Prime := Nat.prime_of_mem_primeFactors (hL_mem p4 (by simp))
      have hp4_o : Odd p4 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p4 (by simp)))
      have hne25 : p4 ≠ 25 := by rintro rfl; norm_num at hp4_p
      have hne27 : p4 ≠ 27 := by rintro rfl; norm_num at hp4_p
      obtain ⟨t, ht⟩ := hp4_o; omega
    have hp5_31 : 31 ≤ p5 := by
      have hp5_o : Odd p5 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p5 (by simp)))
      obtain ⟨t, ht⟩ := hp5_o; omega
    have hp6_37 : 37 ≤ p6 := by
      have hp6_o : Odd p6 := hq_odd.of_dvd_nat hp6_dvd_q
      have hne33 : p6 ≠ 33 := by rintro rfl; norm_num at hp6_pr
      have hne35 : p6 ≠ 35 := by rintro rfl; norm_num at hp6_pr
      obtain ⟨t, ht⟩ := hp6_o; omega
    have hp7_41 : 41 ≤ p7 := by
      have hp7_o : Odd p7 := hq_odd.of_dvd_nat hp7_dvd_q
      have hne39 : p7 ≠ 39 := by rintro rfl; norm_num at hp7_pr
      obtain ⟨t, ht⟩ := hp7_o; omega
    have h5b_ge25 : 25 ≤ 5 ^ b := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb_ge2
    have hprod4_ge : 215441 ≤ p1 * p2 * p3 * p4 := by
      have h12 : 17 * 19 ≤ p1 * p2 := Nat.mul_le_mul hp1_17 hp2_19
      have h123 : 7429 ≤ p1 * p2 * p3 := le_trans (by norm_num) (Nat.mul_le_mul h12 hp3_23)
      exact le_trans (by norm_num) (Nat.mul_le_mul h123 hp4_29)
    have hprod5_ge : 6678671 ≤ p1 * p2 * p3 * p4 * p5 :=
      le_trans (by norm_num) (Nat.mul_le_mul hprod4_ge hp5_31)
    have hprod6_ge : 247110827 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
      le_trans (by norm_num) (Nat.mul_le_mul hprod5_ge hp6_37)
    have hprod7_ge : 10131543907 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 :=
      le_trans (by norm_num) (Nat.mul_le_mul hprod6_ge hp7_41)
    -- Prove 2 ∣ excess (since m cannot be a square)
    have h2_dvd_ex : 2 ∣ excess := by
      have h2_sigm : 2 ∣ sigma m := by
        by_contra hnot2
        have hall_ge2 : ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p := by
          intro p hp
          have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
          have hfac_eq : q.factorization p = m.factorization p := by
            have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
            rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
              Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_of_ne hne5,
              zero_add]
          have hpos : 0 < m.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpm))
          have hnot_odd : ¬ Odd (m.factorization p) := by
            intro hodd_e
            have h2p : 2 ∣ sigma (p ^ m.factorization p) := by
              rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hpm)]
              exact two_dvd_sigPow_of_odd_odd (hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)) hodd_e
            exact hnot2 (h2p.trans (dvd_sigma_of_mem_primeFactors hm_ne hpm))
          rw [Nat.not_odd_iff_even] at hnot_odd
          obtain ⟨t, ht⟩ := hnot_odd
          omega
        have hsq_dvd : (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 ∣ q := by
          have h1 : (∏ p ∈ q.primeFactors, p) ^ 2 = (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 := by
            have h2 : ∏ p ∈ q.primeFactors, p = [p1, p2, p3, p4, p5, p6, p7].prod := by
              have hnod : L.Nodup := q.primeFactors.sort_nodup (· ≤ ·)
              have hto : L.toFinset = q.primeFactors := q.primeFactors.sort_toFinset (· ≤ ·)
              rw [hL_eq] at hnod hto
              simpa [hto] using List.prod_toFinset id hnod
            rw [h2]; simp [List.prod_cons, mul_assoc]
          rw [← h1, ← Finset.prod_pow]
          have h3 : (∏ p ∈ q.primeFactors, p ^ 2) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
            Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hall_ge2 p hp))
          rwa [← Nat.prod_primeFactors_pow_factorization hq_ne] at h3
        have hle_sq : 25 * (10131543907 * 10131543907) ≤ m := by
          have h1 : 10131543907 * 10131543907 ≤ (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 := by
            rw [pow_two]; exact Nat.mul_le_mul hprod7_ge hprod7_ge
          have h2 : (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 ≤ q := Nat.le_of_dvd hq_pos hsq_dvd
          rw [hmq]; exact Nat.mul_le_mul h5b_ge25 (h1.trans h2)
        have hbig : MAX_M < 25 * (10131543907 * 10131543907) := by norm_num [MAX_M]
        omega
      have h2_sign : 2 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h2_sigm _
      exact Nat.dvd_sub h2_sign (dvd_mul_right 2 n)
    -- Split on whether excess ∈ {2, 22}
    by_cases hexc_bad : excess = 2 ∨ excess = 22
    · -- BRANCH 2B: excess ∈ {2, 22} => contradiction via 4084-node checkCase2_ok!
      exfalso
      have h5sig_not : ¬ 5 ∣ sigma m := by
        intro h5s
        have h5_sign : 5 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h5s _
        have h5_2n : 5 ∣ 2 * n := dvd_mul_of_dvd_right h5dvd 2
        have h5_ex : 5 ∣ excess := Nat.dvd_sub h5_sign h5_2n
        rcases hexc_bad with h | h <;> rw [h] at h5_ex <;> omega
      let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
      have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
      have hq_fac_eq : ∀ p ∈ q.primeFactors, q.factorization p = m.factorization p := by
        intro p hp
        have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
        rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_of_ne hne5,
          zero_add]
      have hns3_all : ∀ p ∈ m.primeFactors, ¬ 3 ∣ sigPow p (m.factorization p) := by
        intro p hp h3p
        have : 3 ∣ sigma (p ^ m.factorization p) := by
          rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp)]; exact h3p
        exact h3sig (this.trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
      have hns5_all : ∀ p ∈ m.primeFactors, ¬ 5 ∣ sigPow p (m.factorization p) := by
        intro p hp h5p
        have : 5 ∣ sigma (p ^ m.factorization p) := by
          rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp)]; exact h5p
        exact h5sig_not (this.trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
      have hxs_tv : TailValid 17 xs := by
        apply tailValid_of_sorted
        · intro x hx
          simp only [xs, List.mem_map, Finset.mem_sort] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          exact hq_ge17 p hp
        · intro x hx
          simp only [xs, List.mem_map, Finset.mem_sort] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
          refine ⟨Nat.prime_of_mem_primeFactors hp,
            hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)), ?_, ?_⟩
          · rw [hq_fac_eq p hp]; exact hns3_all p hpm
          · rw [hq_fac_eq p hp]; exact hns5_all p hpm
        · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
      have hxs_prod : listProd xs = q := by
        have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) =
            (L0.map (fun p => p ^ q.factorization p)).prod := by
          intro L0
          induction L0 with
          | nil => simp [listProd]
          | cons p ps ih => simp [listProd, ih]
        rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
        exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
      have hxs_sig : listSig xs = sigma q := by
        rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
      have hsig_m : sigma m = sigPow 5 b * sigma q := by
        rw [hmq, sigma_mul_of_coprime hcop5q, sigma_prime_pow_eq (by decide : Nat.Prime 5)]
      have hmax_xs : 5 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
      have hprev_xs : SIG3_PREV * (sigPow 5 b * listSig xs) < 2 * P3_PREV * (5 ^ b * listProd xs) := by
        rw [hsig3am_eq, h3am_eq, hsig_m, hmq] at hd_def
        simpa [hxs_prod, hxs_sig, mul_assoc] using hd_def
      have hab_xs : 2 * P3 * (5 ^ b * listProd xs) < SIG3 * (sigPow 5 b * listSig xs) := by
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq
        simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
      have hexc_xs : SIG3 * (sigPow 5 b * listSig xs) = 2 * P3 * (5 ^ b * listProd xs) + 2 ∨
          SIG3 * (sigPow 5 b * listSig xs) = 2 * P3 * (5 ^ b * listProd xs) + 22 := by
        have h1 : sigma n = 2 * n + excess := by omega
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at h1
        rw [hxs_prod, hxs_sig]
        have h2eq : 2 * (P3 * (5 ^ b * q)) = 2 * P3 * (5 ^ b * q) := by ring
        rw [h2eq] at h1
        rcases hexc_bad with h2 | h22
        · left; omega
        · right; omega
      have hchk5 : checkFive (checkBox 7 17) (5 ^ (2 * 1)) (sigPow 5 (2 * 1)) 14 = true := by
        simpa [pow_two, sigPow_two] using checkCase2_ok
      refine checkFive_sound hb_ev (hns3_all 5 h5_mem) (hns5_all 5 h5_mem) hxs_len hxs_tv hmax_xs ?_ 14 1 (by decide) hb_ge2 hchk5
      intro hbox_ok
      have hsig5_pos : 0 < sigPow 5 b :=
        lt_of_lt_of_le (pow_pos (by decide : 0 < 5) b)
          ((Nat.le_add_left (5 ^ b) (5 ^ (b - 1))).trans (sigPow_ge_two_terms (p := 5) (e := b) (by omega)))
      refine checkBox_sound 7 17 (5 ^ b) (sigPow 5 b) xs hbox_ok (pow_pos (by decide : 0 < 5) b) hsig5_pos ⟨8, rfl⟩ (by decide)
        hxs_len hxs_tv hmax_xs hprev_xs hab_xs hexc_xs ?_
      intro pref suf hsplit hsuf
      obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
      have hprod_split : listProd pref * listProd suf = q := by
        rw [← listProd_append, ← hsplit, hxs_prod]
      have hsuf_gt1 : 1 < listProd suf := listProd_gt_one hsuf_tv hsuf
      have hpref_pos : 0 < listProd pref := listProd_pos hpref_tv
      have hpref_lt_q : listProd pref < q := by
        rw [← hprod_split]; exact lt_mul_of_one_lt_right hpref_pos hsuf_gt1
      have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
      have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
      set d := 5 ^ b * listProd pref
      have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (5 ^ b) hpref_dvd_q
      have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
      have h3d_mem : 3 ^ a * d ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hnm]
        exact ⟨Nat.mul_dvd_mul_left (3 ^ a) hd_dvd_m, Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩
      have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) :=
        sigma_deficient_iff.mp (hdef _ h3d_mem)
      have hcop3ad : Nat.Coprime (3 ^ a) d := hcop3m.coprime_dvd_right hd_dvd_m
      have hcop5pref : Nat.Coprime (5 ^ b) (listProd pref) := hcop5q.coprime_dvd_right hpref_dvd_q
      rw [sigma_mul_of_coprime hcop3ad, hsig3a_eq, h3a_eq,
        show d = 5 ^ b * listProd pref from rfl, sigma_mul_of_coprime hcop5pref,
        sigma_prime_pow_eq (by decide : Nat.Prime 5), ← hpref_sig] at h3d_def
      simpa [d, mul_assoc] using h3d_def
    · -- BRANCH 2A: excess ∉ {2, 22} => Pure algebraic proof via baseSet2 + covers2_of_goodDiv2_scaled!
      push Not at hexc_bad
      by_cases hex_small : excess < 23
      · have hnot7 : excess ≠ 7 := by obtain ⟨t, ht⟩ := h2_dvd_ex; omega
        have hnot11 : excess ≠ 11 := by obtain ⟨t, ht⟩ := h2_dvd_ex; omega
        obtain ⟨s, hs_sub, hs_sum⟩ := reach2_base3 (by omega) hexc_bad.1 hnot7 hnot11 hexc_bad.2
        have hbase_prop : baseSet2 3 ⊆ n.properDivisors := by
          intro z hz
          have hz8 : z ∈ baseSet2 a := baseSet2_mono (by omega : 3 ≤ a) hz
          have hzd : z ∣ 3 ^ a * 25 := mem_baseSet2_dvd hz8
          have h25_dvd_m : 25 ∣ m := by
            rw [hmq]; exact (show 25 ∣ 5 ^ b by
              have : 25 = 5 ^ 2 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 5 hb_ge2).trans (dvd_mul_right _ _)
          have hq_gt1 : 1 < q := by have : p1 ≤ q := Nat.le_of_dvd hq_pos hp1_dvd_q; omega
          have h25_lt_m : 25 < m := by
            rw [hmq]
            have : 25 * 1 < 5 ^ b * q := Nat.mul_lt_mul_of_le_of_lt h5b_ge25 hq_gt1 (by positivity)
            omega
          rw [Nat.mem_properDivisors]
          refine ⟨hzd.trans (by rw [hnm]; exact Nat.mul_dvd_mul_left _ h25_dvd_m), ?_⟩
          have hz_le : z ≤ 3 ^ a * 25 := Nat.le_of_dvd (by positivity) hzd
          have hlt : 3 ^ a * 25 < 3 ^ a * m := Nat.mul_lt_mul_of_pos_left h25_lt_m (by positivity)
          rw [hnm]; omega
        exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hbase_prop) hs_sum hab_ineq
      · -- 23 ≤ excess, with 2 * excess < 3 * m
        have hp5_le : p5 ≤ 5600 := by
          by_contra hgt
          have h567 : 5600 * 5600 * 5600 < p5 * p6 * p7 :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
          have h1 : 25 * (215441 * (5600 * 5600 * 5600)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
            have hs1 : 215441 * (5600 * 5600 * 5600) < 215441 * (p5 * p6 * p7) := Nat.mul_lt_mul_of_pos_left h567 (by decide)
            have hs2 : 215441 * (p5 * p6 * p7) ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := by
              have : p1 * p2 * p3 * p4 * p5 * p6 * p7 = (p1 * p2 * p3 * p4) * (p5 * p6 * p7) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hprod4_ge
            calc 25 * (215441 * (5600 * 5600 * 5600)) < 25 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge25
          have hbig : MAX_M < 25 * (215441 * (5600 * 5600 * 5600)) := by norm_num [MAX_M]
          omega
        have hp6_le_31k : p6 ≤ 31000 := by
          by_contra hgt
          have h67 : 31000 * 31000 < p6 * p7 := Nat.mul_lt_mul'' (by omega) (by omega)
          have h1 : 25 * (6678671 * (31000 * 31000)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
            have hs1 : 6678671 * (31000 * 31000) < 6678671 * (p6 * p7) := Nat.mul_lt_mul_of_pos_left h67 (by decide)
            have hs2 : 6678671 * (p6 * p7) ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := by
              have : p1 * p2 * p3 * p4 * p5 * p6 * p7 = (p1 * p2 * p3 * p4 * p5) * (p6 * p7) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hprod5_ge
            calc 25 * (6678671 * (31000 * 31000)) < 25 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge25
          have hbig : MAX_M < 25 * (6678671 * (31000 * 31000)) := by norm_num [MAX_M]
          omega
        have hp7_le_25M : p7 ≤ 25000000 := by
          by_contra hgt
          have h1 : 25 * (247110827 * 25000000) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
            have hs1 : 247110827 * 25000000 < 247110827 * p7 := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            have hs2 : 247110827 * p7 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := Nat.mul_le_mul_right p7 hprod6_ge
            calc 25 * (247110827 * 25000000) < 25 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h5b_ge25
          have hbig : MAX_M < 25 * (247110827 * 25000000) := by norm_num [MAX_M]
          omega
        set r5 := (b - 2) % 3
        set b3 := b - 2 - r5
        have hr5_le : r5 ≤ 2 := by omega
        have h5r5_le : 5 ^ r5 ≤ 25 := by interval_cases r5 <;> norm_num
        have hb_split : b = 2 + r5 + b3 := by omega
        have hb3_dvd3 : 3 ∣ b3 := ⟨(b - 2) / 3, by omega⟩
        set M3 := 5 ^ b3 * q
        have hM3_pos : 0 < M3 := Nat.mul_pos (pow_pos (by decide : 0 < 5) b3) hq_pos
        have hm_M3 : m = 25 * 5 ^ r5 * M3 := by
          rw [hmq, hb_split, pow_add, pow_add]
          have : 5 ^ 2 = 25 := by norm_num
          rw [this]; ring
        have hM3_not3 : ¬ 3 ∣ M3 := fun h3 => hm_not3 (h3.trans ⟨25 * 5 ^ r5, by rw [mul_comm]; exact hm_M3⟩)
        have hM3_v5 : M3.factorization 5 = b3 := by
          rw [Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hq_not5, add_zero]
        have hM3_pf : ∀ p ∈ M3.primeFactors, p ≠ 5 → p ∈ q.primeFactors := by
          intro p hp hp5
          rw [Nat.mem_primeFactors] at hp ⊢
          refine ⟨hp.1, ?_, hq_ne⟩
          have hcop : Nat.Coprime p (5 ^ b3) :=
            ((Nat.coprime_primes hp.1 (by decide : Nat.Prime 5)).mpr hp5).pow_right b3
          exact hcop.dvd_mul_left.mp hp.2.1
        have hdiv2_proper : ∀ D, 0 < D → D ∣ M3 → D < M3 → ∀ z, z ∣ 3 ^ a * 25 * D → z ∈ n.properDivisors := by
          intro D hD_pos hDM hDlt z hzd
          rw [Nat.mem_properDivisors]
          have h25D_dvd : 25 * D ∣ m := by
            rw [hm_M3]; obtain ⟨k, hk⟩ := hDM; exact ⟨5 ^ r5 * k, by rw [hk]; ring⟩
          have h25D_lt : 25 * D < m := by
            rw [hm_M3]
            have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
            have h2 : 25 * D < 25 * M3 := Nat.mul_lt_mul_of_pos_left hDlt (by decide)
            have h3 : 25 * M3 ≤ 25 * 5 ^ r5 * M3 := by
              calc 25 * M3 = 25 * 1 * M3 := by ring
                _ ≤ 25 * 5 ^ r5 * M3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 h1)
            omega
          refine ⟨hzd.trans (by rw [hnm]; calc 3 ^ a * 25 * D = 3 ^ a * (25 * D) := by ring
              _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ h25D_dvd), ?_⟩
          have hz_le : z ≤ 3 ^ a * 25 * D := Nat.le_of_dvd (Nat.mul_pos (by positivity) hD_pos) hzd
          have hlt : 3 ^ a * 25 * D < 3 ^ a * m := by
            rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h25D_lt (by positivity)
          rw [hnm]; omega
        have hp1_M3 : p1 ∣ M3 := hp1_dvd_q.trans (dvd_mul_left q (5 ^ b3))
        set Dt := M3 / p1
        have hM3_Dt : M3 = p1 * Dt := (Nat.mul_div_cancel' hp1_M3).symm
        have hDt_pos : 0 < Dt := by
          by_contra h0; have : Dt = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hM3_Dt; omega
        have hDt_lt : Dt < M3 := by rw [hM3_Dt]; exact lt_mul_of_one_lt_left hDt_pos (by omega)
        have hDt_dvd : Dt ∣ M3 := ⟨p1, by rw [mul_comm]; exact hM3_Dt⟩
        have hm_le_Dt : m ≤ 68750 * Dt := by
          rw [hm_M3, hM3_Dt]
          have h1 : 25 * 5 ^ r5 * p1 ≤ 68750 :=
            (Nat.mul_le_mul (Nat.mul_le_mul_left 25 h5r5_le) hp1_le).trans (by norm_num)
          calc 25 * 5 ^ r5 * (p1 * Dt) = (25 * 5 ^ r5 * p1) * Dt := by ring
            _ ≤ 68750 * Dt := Nat.mul_le_mul_right Dt h1
        have hU_eq : 20 * 3 ^ a = 131220 := by rw [h3a_eq]; norm_num [P3]
        have hex_le_Dt : excess ≤ Dt * (20 * 3 ^ a) := by rw [hU_eq]; omega
        have hBU : 23 * 5600 + 23 ≤ 20 * 3 ^ a := by rw [hU_eq]; decide
        -- Split on p7 ≤ 5600 vs 5600 < p7
        by_cases hp7_B : p7 ≤ 5600
        · have hDt_good : GoodDiv2 5600 Dt := by
            refine ⟨hDt_pos, fun h => hM3_not3 (h.trans hDt_dvd), ?_, ?_⟩
            · have hfac : M3.factorization 5 = Dt.factorization 5 := by
                rw [hM3_Dt, Nat.factorization_mul (by omega) hDt_pos.ne', Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd (fun h => by
                    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
                  zero_add]
              rw [← hfac, hM3_v5]; exact hb3_dvd3
            · intro p hp hp5'
              have hpM : p ∈ M3.primeFactors := by
                rw [Nat.mem_primeFactors] at hp ⊢; exact ⟨hp.1, hp.2.1.trans hDt_dvd, hM3_pos.ne'⟩
              exact (hq_max_p7 p (hM3_pf p hpM hp5')).trans hp7_B
          obtain ⟨A, hA_dvd, hA_cov⟩ := covers2_of_goodDiv2 (by omega : 3 ≤ a) (by decide : 125 ≤ 5600) hBU Dt hDt_good
          obtain ⟨s, hs_sub, hs_sum⟩ := hA_cov excess (by omega) hex_le_Dt
          have hA_prop : A ⊆ n.properDivisors := fun z hz => hdiv2_proper Dt hDt_pos hDt_dvd hDt_lt z (hA_dvd z hz)
          exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA_prop) hs_sum hab_ineq
        · -- 5600 < p7: q.factorization p7 = 1
          have hp7_gt : 5600 < p7 := by omega
          have hq_fac7 : q.factorization p7 = 1 := by
            have hpos : 0 < q.factorization p7 :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp7_mem))
            by_contra hne1
            have hge2 : 2 ≤ q.factorization p7 := by omega
            have hp7_sq : p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2 ∣ q :=
              (hcop_q_le6_p7.pow_right 2).mul_dvd_of_dvd_of_dvd ((dvd_mul_right _ p7).trans hp_prod_dvd)
                ((Nat.pow_dvd_pow p7 hge2).trans (Nat.ordProj_dvd q p7))
            have hle_m : 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2) ≤ m := by
              rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hp7_sq)
            have h56sq : 5600 * 5600 < p7 ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul'' hp7_gt hp7_gt
            have h1 : 25 * (247110827 * (5600 * 5600)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2) := by
              have hs1 : 247110827 * (5600 * 5600) < 247110827 * p7 ^ 2 := Nat.mul_lt_mul_of_pos_left h56sq (by decide)
              have hs2 : 247110827 * p7 ^ 2 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2 := Nat.mul_le_mul_right _ hprod6_ge
              calc 25 * (247110827 * (5600 * 5600)) < 25 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
                _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7 ^ 2) := Nat.mul_le_mul_right _ h5b_ge25
            have hbig : MAX_M < 25 * (247110827 * (5600 * 5600)) := by norm_num [MAX_M]
            omega
          have hp7_M3 : p7 ∣ M3 := hp7_dvd_q.trans (dvd_mul_left q (5 ^ b3))
          set M3_no7 := M3 / p7
          have hM3_no7 : M3 = p7 * M3_no7 := (Nat.mul_div_cancel' hp7_M3).symm
          have hM3no7_pos : 0 < M3_no7 := by
            by_contra h0; have : M3_no7 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hM3_no7; omega
          have hM3no7_lt : M3_no7 < M3 := by rw [hM3_no7]; exact lt_mul_of_one_lt_left hM3no7_pos (by omega)
          have hM3no7_dvd : M3_no7 ∣ M3 := ⟨p7, by rw [mul_comm]; exact hM3_no7⟩
          have hM3no7_not7 : ¬ p7 ∣ M3_no7 := by
            intro h7
            have hp7_sq_M : p7 ^ 2 ∣ M3 := by rw [hM3_no7, pow_two]; exact Nat.mul_dvd_mul_left p7 h7
            have hcop : Nat.Coprime (p7 ^ 2) (5 ^ b3) :=
              ((Nat.coprime_primes hp7_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow _ _
            have h2le : 2 ≤ q.factorization p7 := (hp7_pr.pow_dvd_iff_le_factorization hq_ne).mp (hcop.dvd_mul_left.mp hp7_sq_M)
            omega
          have hM3no7_not3 : ¬ 3 ∣ M3_no7 := fun h => hM3_not3 (h.trans hM3no7_dvd)
          have hM3no7_v5 : M3_no7.factorization 5 = b3 := by
            have hfac : M3.factorization 5 = M3_no7.factorization 5 := by
              rw [hM3_no7, Nat.factorization_mul (by omega) hM3no7_pos.ne', Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd (fun h => by
                  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp7_pr).mp h; omega),
                zero_add]
            rw [← hfac, hM3_v5]
          have hM3no7_ge : 247110827 ≤ M3_no7 := by
            have hd6_M : p1 * p2 * p3 * p4 * p5 * p6 ∣ M3_no7 := by
              have hd6_M3 : p1 * p2 * p3 * p4 * p5 * p6 ∣ M3 :=
                ((dvd_mul_right _ p7).trans hp_prod_dvd).trans (dvd_mul_left q (5 ^ b3))
              rw [hM3_no7] at hd6_M3
              exact hcop_q_le6_p7.dvd_mul_left.mp hd6_M3
            exact hprod6_ge.trans (Nat.le_of_dvd hM3no7_pos hd6_M)
          have hp1_no7 : p1 ∣ M3_no7 := by
            have hcop : Nat.Coprime p1 p7 := (Nat.coprime_primes hp1_pr hp7_pr).mpr (by omega)
            rw [hM3_no7] at hp1_M3
            exact hcop.dvd_mul_left.mp hp1_M3
          set D3_no71 := M3_no7 / p1
          have hM3no7_1 : M3_no7 = p1 * D3_no71 := (Nat.mul_div_cancel' hp1_no7).symm
          have hDt_eq_7 : Dt = p7 * D3_no71 := by
            have h1 : p1 * Dt = p1 * (p7 * D3_no71) := by
              calc p1 * Dt = M3 := hM3_Dt.symm
                _ = p7 * M3_no7 := hM3_no7
                _ = p7 * (p1 * D3_no71) := by rw [hM3no7_1]
                _ = p1 * (p7 * D3_no71) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          have hD3no71_pos : 0 < D3_no71 := by
            by_contra h0; have : D3_no71 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hM3no7_1; omega
          have hD3no71_not3 : ¬ 3 ∣ D3_no71 := fun h => hM3no7_not3 (h.trans ⟨p1, by rw [mul_comm]; exact hM3no7_1⟩)
          have hD3no71_3v5 : 3 ∣ D3_no71.factorization 5 := by
            have hfac : M3_no7.factorization 5 = D3_no71.factorization 5 := by
              rw [hM3no7_1, Nat.factorization_mul (by omega) hD3no71_pos.ne', Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd (fun h => by
                  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
                zero_add]
            rw [← hfac, hM3no7_v5]; exact hb3_dvd3
          by_cases hp6_B : p6 ≤ 5600
          · have hM3no7_pf : ∀ p ∈ M3_no7.primeFactors, p ≠ 5 → p ≤ 5600 := by
              intro p hp hp5'
              have hpM : p ∈ M3.primeFactors := by
                rw [Nat.mem_primeFactors] at hp ⊢; exact ⟨hp.1, hp.2.1.trans hM3no7_dvd, hM3_pos.ne'⟩
              have hpq := hM3_pf p hpM hp5'
              have hp_ne7 : p ≠ p7 := fun h => hM3no7_not7 (h ▸ Nat.dvd_of_mem_primeFactors hp)
              rw [hL_mem_iff] at hpq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
              rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hD3no71_pf : ∀ p ∈ D3_no71.primeFactors, p ≠ 5 → p ≤ 5600 := by
              intro p hp hp5'
              apply hM3no7_pf p _ hp5'
              rw [Nat.mem_primeFactors] at hp ⊢
              exact ⟨hp.1, hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hM3no7_1⟩, hM3no7_pos.ne'⟩
            obtain ⟨A0, hA0_dvd, hA0_cov⟩ := covers2_of_goodDiv2 (by omega : 3 ≤ a) (by decide : 125 ≤ 5600) hBU M3_no7
              ⟨hM3no7_pos, hM3no7_not3, by rw [hM3no7_v5]; exact hb3_dvd3, hM3no7_pf⟩
            have hA0_ndvd7 : ∀ z ∈ A0, ¬ p7 ∣ z := by
              intro z hz h7z
              have h1 : p7 ∣ 3 ^ a * 25 * M3_no7 := h7z.trans (hA0_dvd z hz)
              rcases hp7_pr.dvd_mul.mp h1 with h325 | h7M
              · rcases hp7_pr.dvd_mul.mp h325 with h3a | h25p
                · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 3)).mp (hp7_pr.dvd_of_dvd_pow h3a); omega
                · have h5p : p7 ∣ 5 := hp7_pr.dvd_of_dvd_pow (show p7 ∣ 5 ^ 2 by simpa using h25p)
                  have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 5)).mp h5p; omega
              · exact hM3no7_not7 h7M
            have hp7_ov : 23 * p7 + 23 ≤ M3_no7 * (20 * 3 ^ a) := by
              rw [hU_eq]
              have : 247110827 * 131220 ≤ M3_no7 * 131220 := Nat.mul_le_mul_right 131220 hM3no7_ge
              omega
            obtain ⟨A1, _, hA1_prop, hA1_cov⟩ := covers2_of_goodDiv2_scaled (by omega : 3 ≤ a) (by omega : 0 < p7)
              (by decide : 125 ≤ 5600) hBU hA0_cov hA0_ndvd7 hp7_ov D3_no71
              ⟨hD3no71_pos, hD3no71_not3, hD3no71_3v5, hD3no71_pf⟩
            rw [← hDt_eq_7] at hA1_prop hA1_cov
            obtain ⟨s, hs_sub, hs_sum⟩ := hA1_cov excess (by omega) hex_le_Dt
            have hA1_proper : A1 ⊆ n.properDivisors := by
              intro z hz
              rcases hA1_prop z hz with hz0 | ⟨_, hzd⟩
              · exact hdiv2_proper M3_no7 hM3no7_pos hM3no7_dvd hM3no7_lt z (hA0_dvd z hz0)
              · exact hdiv2_proper Dt hDt_pos hDt_dvd hDt_lt z hzd
            exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA1_proper) hs_sum hab_ineq
          · -- 5600 < p6 < p7: also prove q.factorization p6 = 1
            have hp6_gt : 5600 < p6 := by omega
            have hd5_q : p1 * p2 * p3 * p4 * p5 ∣ q :=
              ((dvd_mul_right _ p6).trans (dvd_mul_right _ p7)).trans hp_prod_dvd
            have hq_fac6 : q.factorization p6 = 1 := by
              have hpos : 0 < q.factorization p6 :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp6_mem))
              by_contra hne1
              have hge2 : 2 ≤ q.factorization p6 := by omega
              have hcop5_67 : Nat.Coprime (p1 * p2 * p3 * p4 * p5) (p6 ^ 2 * p7) :=
                (hcop_q_le5_p6.pow_right 2).mul_right hcop_q_le5_p7
              have hcop67 : Nat.Coprime (p6 ^ 2) p7 := ((Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)).pow_left 2
              have hd67 : p6 ^ 2 * p7 ∣ q :=
                hcop67.mul_dvd_of_dvd_of_dvd ((Nat.pow_dvd_pow p6 hge2).trans (Nat.ordProj_dvd q p6)) hp7_dvd_q
              have hfull : (p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7) ∣ q := hcop5_67.mul_dvd_of_dvd_of_dvd hd5_q hd67
              have hle_m : 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) ≤ m := by
                rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hfull)
              have hk3 : 5600 * 5600 * 5600 < p6 ^ 2 * p7 := by
                rw [pow_two]; exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hp6_gt hp6_gt) (by omega)
              have h1 : 25 * (6678671 * (5600 * 5600 * 5600)) < 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) := by
                have hs1 : 6678671 * (5600 * 5600 * 5600) < 6678671 * (p6 ^ 2 * p7) := Nat.mul_lt_mul_of_pos_left hk3 (by decide)
                have hs2 : 6678671 * (p6 ^ 2 * p7) ≤ (p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7) := Nat.mul_le_mul_right _ hprod5_ge
                calc 25 * (6678671 * (5600 * 5600 * 5600)) < 25 * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) :=
                      Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
                  _ ≤ 5 ^ b * ((p1 * p2 * p3 * p4 * p5) * (p6 ^ 2 * p7)) := Nat.mul_le_mul_right _ h5b_ge25
              have hbig : MAX_M < 25 * (6678671 * (5600 * 5600 * 5600)) := by norm_num [MAX_M]
              omega
            have hp6_no7 : p6 ∣ M3_no7 := by
              have hcop : Nat.Coprime p6 p7 := (Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)
              have hp6_M : p6 ∣ M3 := hp6_dvd_q.trans (dvd_mul_left q (5 ^ b3))
              rw [hM3_no7] at hp6_M
              exact hcop.dvd_mul_left.mp hp6_M
            set D0 := M3_no7 / p6
            have hM3no7_D0 : M3_no7 = p6 * D0 := (Nat.mul_div_cancel' hp6_no7).symm
            have hD0_pos : 0 < D0 := by
              by_contra h0; have : D0 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hM3no7_D0; omega
            have hD0_not6 : ¬ p6 ∣ D0 := by
              intro h6
              have hp6_sq_M : p6 ^ 2 ∣ M3 := by
                rw [hM3_no7, hM3no7_D0, pow_two]; obtain ⟨k, hk⟩ := h6; exact ⟨p7 * k, by rw [hk]; ring⟩
              have hcop : Nat.Coprime (p6 ^ 2) (5 ^ b3) :=
                ((Nat.coprime_primes hp6_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow _ _
              have h2le : 2 ≤ q.factorization p6 := (hp6_pr.pow_dvd_iff_le_factorization hq_ne).mp (hcop.dvd_mul_left.mp hp6_sq_M)
              omega
            have hD0_not7 : ¬ p7 ∣ D0 := fun h7 => hM3no7_not7 (h7.trans ⟨p6, by rw [mul_comm]; exact hM3no7_D0⟩)
            have hD0_dvd_M : D0 ∣ M3 := dvd_trans ⟨p6, by rw [mul_comm]; exact hM3no7_D0⟩ hM3no7_dvd
            have hD0_not3 : ¬ 3 ∣ D0 := fun h => hM3_not3 (h.trans hD0_dvd_M)
            have hD0_3v5 : 3 ∣ D0.factorization 5 := by
              have hfac : M3_no7.factorization 5 = D0.factorization 5 := by
                rw [hM3no7_D0, Nat.factorization_mul (by omega) hD0_pos.ne', Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd (fun h => by
                    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp6_pr).mp h; omega),
                  zero_add]
              rw [← hfac, hM3no7_v5]; exact hb3_dvd3
            have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ 5600 := by
              intro p hp hp5'
              have hpM : p ∈ M3.primeFactors := by
                rw [Nat.mem_primeFactors] at hp ⊢; exact ⟨hp.1, hp.2.1.trans hD0_dvd_M, hM3_pos.ne'⟩
              have hpq := hM3_pf p hpM hp5'
              have hp_ne6 : p ≠ p6 := fun h => hD0_not6 (h ▸ Nat.dvd_of_mem_primeFactors hp)
              have hp_ne7 : p ≠ p7 := fun h => hD0_not7 (h ▸ Nat.dvd_of_mem_primeFactors hp)
              rw [hL_mem_iff] at hpq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
              rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hD0_ge : 6678671 ≤ D0 := by
              have hd5_Mno7 : p1 * p2 * p3 * p4 * p5 ∣ M3_no7 := by
                have hd5_M : p1 * p2 * p3 * p4 * p5 ∣ M3 := hd5_q.trans (dvd_mul_left q (5 ^ b3))
                rw [hM3_no7] at hd5_M
                exact hcop_q_le5_p7.dvd_mul_left.mp hd5_M
              rw [hM3no7_D0] at hd5_Mno7
              exact hprod5_ge.trans (Nat.le_of_dvd hD0_pos (hcop_q_le5_p6.dvd_mul_left.mp hd5_Mno7))
            have hp1_D0 : p1 ∣ D0 := by
              have hcop : Nat.Coprime p1 p6 := (Nat.coprime_primes hp1_pr hp6_pr).mpr (by omega)
              rw [hM3no7_D0] at hp1_no7
              exact hcop.dvd_mul_left.mp hp1_no7
            set D01 := D0 / p1
            have hD0_1 : D0 = p1 * D01 := (Nat.mul_div_cancel' hp1_D0).symm
            have hDt_eq_67 : Dt = (p6 * p7) * D01 := by
              have h1 : p1 * Dt = p1 * ((p6 * p7) * D01) := by
                calc p1 * Dt = M3 := hM3_Dt.symm
                  _ = p7 * M3_no7 := hM3_no7
                  _ = p7 * (p6 * D0) := by rw [hM3no7_D0]
                  _ = p7 * (p6 * (p1 * D01)) := by rw [hD0_1]
                  _ = p1 * ((p6 * p7) * D01) := by ring
              exact Nat.eq_of_mul_eq_mul_left (by omega) h1
            have hD01_pos : 0 < D01 := by
              by_contra h0; have : D01 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hD0_1; omega
            have hD01_good : GoodDiv2 5600 D01 := by
              refine ⟨hD01_pos, fun h => hD0_not3 (h.trans ⟨p1, by rw [mul_comm]; exact hD0_1⟩), ?_, ?_⟩
              · have hfac : D0.factorization 5 = D01.factorization 5 := by
                  rw [hD0_1, Nat.factorization_mul (by omega) hD01_pos.ne', Finsupp.add_apply,
                    Nat.factorization_eq_zero_of_not_dvd (fun h => by
                      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp1_pr).mp h; omega),
                    zero_add]
                rw [← hfac]; exact hD0_3v5
              · intro p hp hp5'
                apply hD0_pf p _ hp5'
                rw [Nat.mem_primeFactors] at hp ⊢
                exact ⟨hp.1, hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hD0_1⟩, hD0_pos.ne'⟩
            have hD0_good : GoodDiv2 5600 D0 := ⟨hD0_pos, hD0_not3, hD0_3v5, hD0_pf⟩
            -- Step 1: A0 on D0
            obtain ⟨A0, hA0_dvd, hA0_cov⟩ := covers2_of_goodDiv2 (by omega : 3 ≤ a) (by decide : 125 ≤ 5600) hBU D0 hD0_good
            have hA0_ndvd6 : ∀ z ∈ A0, ¬ p6 ∣ z := by
              intro z hz h6z
              have h1 : p6 ∣ 3 ^ a * 25 * D0 := h6z.trans (hA0_dvd z hz)
              rcases hp6_pr.dvd_mul.mp h1 with h325 | h6D
              · rcases hp6_pr.dvd_mul.mp h325 with h3a | h25p
                · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 3)).mp (hp6_pr.dvd_of_dvd_pow h3a); omega
                · have h5p : p6 ∣ 5 := hp6_pr.dvd_of_dvd_pow (show p6 ∣ 5 ^ 2 by simpa using h25p)
                  have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 5)).mp h5p; omega
              · exact hD0_not6 h6D
            have hp6_ov : 23 * p6 + 23 ≤ D0 * (20 * 3 ^ a) := by
              rw [hU_eq]
              have : 6678671 * 131220 ≤ D0 * 131220 := Nat.mul_le_mul_right 131220 hD0_ge
              omega
            -- Step 2: A1 on p6 * D0 (= M3_no7)
            obtain ⟨A1, _, hA1_prop, hA1_cov⟩ := covers2_of_goodDiv2_scaled (by omega : 3 ≤ a) (by omega : 0 < p6)
              (by decide : 125 ≤ 5600) hBU hA0_cov hA0_ndvd6 hp6_ov D0 hD0_good
            have hA1_dvd : ∀ z ∈ A1, z ∣ 3 ^ a * 25 * M3_no7 := by
              intro z hz
              rcases hA1_prop z hz with hz0 | ⟨_, hzd⟩
              · exact (hA0_dvd z hz0).trans (Nat.mul_dvd_mul_left _ ⟨p6, by rw [mul_comm]; exact hM3no7_D0⟩)
              · rwa [← hM3no7_D0] at hzd
            have hA1_ndvd7 : ∀ z ∈ A1, ¬ p7 ∣ z := by
              intro z hz h7z
              have h1 : p7 ∣ 3 ^ a * 25 * M3_no7 := h7z.trans (hA1_dvd z hz)
              rcases hp7_pr.dvd_mul.mp h1 with h325 | h7M
              · rcases hp7_pr.dvd_mul.mp h325 with h3a | h25p
                · have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 3)).mp (hp7_pr.dvd_of_dvd_pow h3a); omega
                · have h5p : p7 ∣ 5 := hp7_pr.dvd_of_dvd_pow (show p7 ∣ 5 ^ 2 by simpa using h25p)
                  have := (Nat.prime_dvd_prime_iff_eq hp7_pr (by decide : Nat.Prime 5)).mp h5p; omega
              · exact hM3no7_not7 h7M
            have hp7_ov : 23 * p7 + 23 ≤ p6 * D0 * (20 * 3 ^ a) := by
              rw [← hM3no7_D0, hU_eq]
              have : 247110827 * 131220 ≤ M3_no7 * 131220 := Nat.mul_le_mul_right 131220 hM3no7_ge
              omega
            -- Step 3: A2 on p7 * D0 (= M3 / p6)
            obtain ⟨A2, _, hA2_prop, hA2_cov⟩ := covers2_of_goodDiv2_scaled (by omega : 3 ≤ a) (by omega : 0 < p7)
              (by decide : 125 ≤ 5600) hBU hA1_cov hA1_ndvd7 hp7_ov D0 hD0_good
            have hA2_ndvd67 : ∀ z ∈ A2, ¬ p6 * p7 ∣ z := by
              intro z hz h67z
              rcases hA2_prop z hz with hz1 | ⟨_, hzd⟩
              · exact hA1_ndvd7 z hz1 ((dvd_mul_left p7 p6).trans h67z)
              · have h6z : p6 ∣ 3 ^ a * 25 * (p7 * D0) := ((dvd_mul_right p6 p7).trans h67z).trans hzd
                rcases hp6_pr.dvd_mul.mp h6z with h325 | h67D
                · rcases hp6_pr.dvd_mul.mp h325 with h3a | h25p
                  · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 3)).mp (hp6_pr.dvd_of_dvd_pow h3a); omega
                  · have h5p : p6 ∣ 5 := hp6_pr.dvd_of_dvd_pow (show p6 ∣ 5 ^ 2 by simpa using h25p)
                    have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 5)).mp h5p; omega
                · rcases hp6_pr.dvd_mul.mp h67D with h67 | h6D
                  · have := (Nat.prime_dvd_prime_iff_eq hp6_pr hp7_pr).mp h67; omega
                  · exact hD0_not6 h6D
            have hp67_ov : 23 * (p6 * p7) + 23 ≤ p7 * D0 * (20 * 3 ^ a) := by
              have h1 : 23 * (p6 * p7) + 23 ≤ (23 * p6 + 23) * p7 := by
                have : (23 * p6 + 23) * p7 = 23 * (p6 * p7) + 23 * p7 := by ring
                omega
              have h2 : (23 * p6 + 23) * p7 ≤ (D0 * (20 * 3 ^ a)) * p7 := Nat.mul_le_mul_right p7 hp6_ov
              have h3 : (D0 * (20 * 3 ^ a)) * p7 = p7 * D0 * (20 * 3 ^ a) := by ring
              omega
            -- Step 4: A3 on (p6 * p7) * D01 (= Dt)
            obtain ⟨A3, _, hA3_prop, hA3_cov⟩ := covers2_of_goodDiv2_scaled (by omega : 3 ≤ a)
              (Nat.mul_pos (by omega) (by omega) : 0 < p6 * p7) (by decide : 125 ≤ 5600) hBU
              hA2_cov hA2_ndvd67 hp67_ov D01 hD01_good
            rw [← hDt_eq_67] at hA3_prop hA3_cov
            obtain ⟨s, hs_sub, hs_sum⟩ := hA3_cov excess (by omega) hex_le_Dt
            have hMno6_dvd : p7 * D0 ∣ M3 := ⟨p6, by rw [hM3_no7, hM3no7_D0]; ring⟩
            have hMno6_lt : p7 * D0 < M3 := by
              have h1 : p7 * D0 * p6 = M3 := by rw [hM3_no7, hM3no7_D0]; ring
              rw [← h1]; exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hD0_pos) (by omega)
            have hA3_proper : A3 ⊆ n.properDivisors := by
              intro z hz
              rcases hA3_prop z hz with hz2 | ⟨_, hzd⟩
              · rcases hA2_prop z hz2 with hz1 | ⟨_, hzd2⟩
                · exact hdiv2_proper M3_no7 hM3no7_pos hM3no7_dvd hM3no7_lt z (hA1_dvd z hz1)
                · exact hdiv2_proper (p7 * D0) (Nat.mul_pos (by omega) hD0_pos) hMno6_dvd hMno6_lt z hzd2
              · exact hdiv2_proper Dt hDt_pos hDt_dvd hDt_lt z hzd
            exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA3_proper) hs_sum hab_ineq

end OMA.E470C9A8

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.E470C9A8.main_proof
