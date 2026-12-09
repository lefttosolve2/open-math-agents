import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H3

Let `n < 10 ^ 21` be an odd primitive abundant number with 8 distinct prime factors, `3 ^ 14 ‖ n`,
`5 ∣ n`, and `¬ 7 ∣ n`. Write `n = 3 ^ 14 * m` with `3 ∤ m`, and `m = 5 ^ b * q` with `5 ∤ q`.
Since `(n / 3).Deficient` and `m.Deficient`, the excess `e := σ(n) - 2 * n` satisfies
`0 < e < σ(m) < 2 * m`.

We split on whether `3 ∣ σ(m)`:
1. If `3 ∣ σ(m)`, then `3 ∣ e`. Subset sums of `{3 ^ i, 5 * 3 ^ i : 0 ≤ i ≤ 14}` cover every
   multiple of 3 up to `3 * k0` where `k0 = 4 * 3 ^ 13 - 1 = 6377291`. An inductive divisor-chain
   covering lemma builds a subset of `n.properDivisors` covering all multiples of 3 up to `2 * m`,
   proving `n.Pseudoperfect`.
2. If `¬ 3 ∣ σ(m)`, then every prime `p ∣ m` with `p ≡ 2 (mod 3)` divides `m` to an even power,
   so `5 ^ 2 ∣ m` and `¬ 11 ∣ q`, `¬ 13 ∣ q` (since `3 ^ 14 * 5 ^ 2 * 11` and `3 ^ 14 * 5 ^ 2 * 13`
   are abundant). Moreover `m` cannot be a square, so `2 ∣ σ(m)` and `2 ∣ e`.
   - Subset sums of `{3 ^ i, 5 * 3 ^ i, 25 * 3 ^ i : 0 ≤ i ≤ 14}` cover every integer in
     `[0, 20 * 3 ^ 14]` except `{2, 7, 11, 22}`. By an inductive divisor-chain covering lemma on
     `D = (5 ^ (b - 2 - r5) * q) / p1`, every integer in `[23, 2 * m]` is covered by proper
     divisors of `n`, proving `n.Pseudoperfect` whenever `e ∉ {2, 22}`.
   - The remaining case `e ∈ {2, 22}` with `¬ 3 ∣ σ(m)` is refuted by an 8602-node certified
     branch-and-bound kernel check with O(1) leaf divisibility tests.
-/

namespace OMA.E470H4R1H2R1H3

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 4782969             -- 3 ^ 14
private def SIG3 : ℕ := 7174453           -- (3 ^ 15 - 1) / 2
private def P3_PREV : ℕ := 1594323        -- 3 ^ 13
private def SIG3_PREV : ℕ := 2391484      -- (3 ^ 14 - 1) / 2
private def MAX_M : ℕ := 209075158128768  -- (10 ^ 21 - 1) / 3 ^ 14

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
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ ¬ 3 ∣ sigPow p e ∧ TailValid (p + 2) xs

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

private lemma sigma_three_pow_14 : sigma (3 ^ 14) = SIG3 := by
  have h := two_mul_sigma_three_pow 14
  have hval : 2 * SIG3 + 1 = 3 ^ 15 := by norm_num [SIG3]
  omega

private lemma sigma_three_pow_13 : sigma (3 ^ 13) = SIG3_PREV := by
  have h := two_mul_sigma_three_pow 13
  have hval : 2 * SIG3_PREV + 1 = 3 ^ 14 := by norm_num [SIG3_PREV]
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

private lemma covers_of_goodDiv {a : ℕ} (ha : 1 ≤ a) (hk25 : 25 ≤ 4 * 3 ^ (a - 1) - 1) :
    ∀ D, GoodDiv (4 * 3 ^ (a - 1) - 1) D →
      ∃ A : Finset ℕ, (∀ z ∈ A, z ∣ 3 ^ a * 5 * D) ∧
        CoversMultiplesOfThree A (D * (4 * 3 ^ (a - 1) - 1)) := by
  set k0 := 4 * 3 ^ (a - 1) - 1
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro ⟨hD_pos, hD_not3, hD_ev5, hD_pf⟩
    by_cases hD1 : D = 1
    · subst hD1
      refine ⟨baseSet a, ?_, ?_⟩
      · intro z hz
        simpa using mem_baseSet_dvd hz
      · intro k hk
        have h1 : k < 4 * 3 ^ (a - 1) := by
          have : 0 < 3 ^ (a - 1) := pow_pos (by decide : 0 < 3) (a - 1)
          omega
        exact reach_three_mul ha h1
    · by_cases h5D : 5 ∣ D
      · have h5_pos : 0 < D.factorization 5 :=
          (by decide : Nat.Prime 5).factorization_pos_of_dvd hD_pos.ne' h5D
        obtain ⟨t, ht⟩ := hD_ev5
        have h5_ge2 : 2 ≤ D.factorization 5 := by omega
        have h25D : 25 ∣ D := by
          have := Nat.pow_dvd_pow 5 h5_ge2
          exact this.trans (Nat.ordProj_dvd D 5)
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
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
        let B := (baseSet a).image (fun x => D * x)
        have hdisj : Disjoint A0 B := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          simp only [B, mem_image] at hzB
          obtain ⟨x, _, rfl⟩ := hzB
          have h1 : D ∣ 3 ^ a * 5 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
          rw [hD_eq] at h1
          have h2 : 25 ∣ 3 ^ a * 5 := by
            have : D0 * 25 ∣ D0 * (3 ^ a * 5) := by
              have hl : D0 * 25 = 25 * D0 := by ring
              have hr : D0 * (3 ^ a * 5) = 3 ^ a * 5 * D0 := by ring
              rwa [hl, hr]
            exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
          have h3 : 5 ∣ 3 ^ a := by
            have : 5 * 5 ∣ 5 * 3 ^ a := by simpa [mul_comm] using h2
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp this
          have h4 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3
          omega
        have hov : D ≤ D0 * k0 + 1 := by
          have : 25 * D0 ≤ k0 * D0 := Nat.mul_le_mul_right D0 hk25
          rw [hD_eq]; nlinarith
        have hcov := covers_extend ha hD_pos hA0_cov hdisj hov
        refine ⟨A0 ∪ B, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hzA | hzB
          · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨25, by rw [mul_comm]; exact hD_eq⟩)
          · simp only [B, mem_image] at hzB
            obtain ⟨x, hx, rfl⟩ := hzB
            have h1 := mem_baseSet_dvd hx
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right h1 D
        · intro k hk
          exact hcov k (le_trans hk (Nat.le_add_left _ _))
      · have hp_ex : ∃ p, p.Prime ∧ p ∣ D := Nat.exists_prime_and_dvd hD1
        obtain ⟨p, hp_pr, hpD⟩ := hp_ex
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
        have hD0_lt : D0 < D := by
          have hp2 : 1 < p := hp_pr.one_lt
          rw [hD_eq]
          exact lt_mul_of_one_lt_left hD0_pos hp2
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
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
        let B := (baseSet a).image (fun x => D * x)
        have hdisj : Disjoint A0 B := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          simp only [B, mem_image] at hzB
          obtain ⟨x, _, rfl⟩ := hzB
          have h1 : D ∣ 3 ^ a * 5 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
          rw [hD_eq] at h1
          have h2 : p ∣ 3 ^ a * 5 := by
            have : D0 * p ∣ D0 * (3 ^ a * 5) := by
              have hl : D0 * p = p * D0 := by ring
              have hr : D0 * (3 ^ a * 5) = 3 ^ a * 5 * D0 := by ring
              rwa [hl, hr]
            exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
          rcases hp_pr.dvd_mul.mp h2 with h3a | h5p
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).mp (hp_pr.dvd_of_dvd_pow h3a))
          · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 5)).mp h5p)
        have hov : D ≤ D0 * k0 + 1 := by
          have : p * D0 ≤ k0 * D0 := Nat.mul_le_mul_right D0 hp_le
          rw [hD_eq]; nlinarith
        have hcov := covers_extend ha hD_pos hA0_cov hdisj hov
        refine ⟨A0 ∪ B, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hzA | hzB
          · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨p, by rw [mul_comm]; exact hD_eq⟩)
          · simp only [B, mem_image] at hzB
            obtain ⟨x, hx, rfl⟩ := hzB
            have h1 := mem_baseSet_dvd hx
            rw [mul_comm]
            exact Nat.mul_dvd_mul_right h1 D
        · intro k hk
          exact hcov k (le_trans hk (Nat.le_add_left _ _))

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
          have h3 : 23 * (125 * D0) + 23 ≤ D0 * (23 * 125 + 23) := by nlinarith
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
        have hD0_lt : D0 < D := by
          rw [hD_eq]
          exact lt_mul_of_one_lt_left hD0_pos hp_pr.one_lt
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
          have h3 : 23 * (p * D0) + 23 ≤ D0 * (23 * p + 23) := by nlinarith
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

/- ### Branch 2B: 8602-node certified kernel check ruling out `excess ∈ {2, 22}` -/

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, htail⟩ => by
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
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, _, htail⟩, hp, hpb => by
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
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, htail⟩ => by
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
    obtain ⟨h1, h2, h3, h4, h5, htail⟩ := hv
    obtain ⟨hxs, c, hys⟩ := ih htail
    exact ⟨⟨h1, h2, h3, h4, h5, hxs⟩, c, hys⟩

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
    obtain ⟨_, hp, _, he, _, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private lemma tailValid_of_sorted :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      (∀ x ∈ xs, nextP ≤ x.1) →
      (∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ ¬ 3 ∣ sigPow x.1 x.2) →
      xs.Pairwise (fun a b => a.1 < b.1) →
      TailValid nextP xs
  | _, [], _, _, _ => trivial
  | nextP, (p, e) :: xs, hge, hprop, hpw => by
    obtain ⟨hp, hodd, he, hns3⟩ := hprop (p, e) (List.mem_cons_self ..)
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    refine ⟨hge (p, e) (List.mem_cons_self ..), hp, hodd, he, hns3, ?_⟩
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

private lemma quickOk_of_prime_ge17 {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) : quickOk p = true := by
  unfold quickOk
  have hne : ∀ q, q.Prime → q < 17 → p % q ≠ 0 := by
    intro q hq hq17 hmod
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hne 3 (by decide) (by decide), hne 5 (by decide) (by decide)⟩,
    hne 7 (by decide) (by decide)⟩, hne 11 (by decide) (by decide)⟩,
    hne 13 (by decide) (by decide)⟩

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
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hpe : nextNo3 nextP ≤ p ^ e := hc_le.trans (Nat.le_self_pow he.ne' p)
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by
      unfold nextNo3; split_ifs <;> omega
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
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, htail⟩ => by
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
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, htail⟩, _ => by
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

private def checkExcOne (pMin curM curSig d exc : ℕ) : Bool :=
  let lhs := SIG3 * curSig
  if lhs <= exc then true
  else
    let rhs := lhs - exc
    if rhs % d != 0 then true
    else
      let p := rhs / d
      if p < pMin || curM * p > MAX_M || p % 6 != 1 || !quickOk p then true
      else false

private def checkLeafPow (curM curSig p pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe > MAX_M then true
    else
      let ok :=
        if sp % 3 == 0 then true
        else
          let m := curM * pe
          let sm := curSig * sp
          !(SIG3 * sm > 2 * P3 * m && SIG3 * sm <= 2 * P3 * m + 22)
      ok && checkLeafPow curM curSig p (pe * p) (sp + pe * p) fuel

private def checkLeafHigh (curM curSig p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * p * p > MAX_M then true
    else
      let ok := if quickOk p then checkLeafPow curM curSig p (p * p) (1 + p + p * p) 16 else true
      ok && checkLeafHigh curM curSig (p + 2) fuel

private def checkPow (rem p curM curSig pe sp : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * tailMinProd (p + 2) (rem - 1) > MAX_M then true
    else
      let ok :=
        if sp % 3 == 0 then true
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

private def checkBox : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, pMin, curM, curSig =>
    let lhs := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if curM * tailMinProd pMin 1 > MAX_M then true
    else if lhs * tailUbNum pMin 1 <= rhs * tailUbDen pMin 1 then true
    else if rhs <= lhs then true
    else
      let d := rhs - lhs
      checkExcOne pMin curM curSig d 2 &&
      checkExcOne pMin curM curSig d 22 &&
      checkLeafHigh curM curSig pMin 500
  | rem + 2, pMin, curM, curSig =>
    let lhs := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if curM * tailMinProd pMin (rem + 2) > MAX_M then true
    else if lhs * tailUbNum pMin (rem + 2) <= rhs * tailUbDen pMin (rem + 2) then true
    else checkLoop (rem + 2) pMin curM curSig lhs rhs (fun np nm ns => checkBox (rem + 1) np nm ns) 500

private def checkFive (f : ℕ → ℕ → Bool) (pe5 sp5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if pe5 * tailMinProd 17 6 > MAX_M then true
    else
      let ok := if sp5 % 3 == 0 then true else f pe5 sp5
      ok && checkFive f (pe5 * 25) (sp5 + pe5 * 5 + pe5 * 25) fuel

private theorem checkCase2_ok : checkFive (checkBox 6 17) 25 31 12 = true := by decide +kernel

private lemma checkExcOne_sound {pMin curM curSig d exc p : ℕ}
    (hchk : checkExcOne pMin curM curSig d exc = true)
    (hd : d = 2 * P3 * curM - SIG3 * curSig)
    (hpref : SIG3 * curSig < 2 * P3 * curM)
    (hp_ge : pMin ≤ p) (hp_pr : p.Prime) (hp17 : 17 ≤ p)
    (hp_odd : Odd p) (hns3 : ¬ 3 ∣ sigPow p 1)
    (hmax : curM * p ≤ MAX_M)
    (hexc : SIG3 * (curSig * sigPow p 1) = 2 * P3 * (curM * p) + exc) : False := by
  have hd_pos : 0 < d := by omega
  have hsig1 : sigPow p 1 = 1 + p := sigPow_one p
  rw [hsig1] at hexc hns3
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
  have hp6 : p % 6 = 1 := by
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_pr).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have h1p3 : (1 + p) % 3 ≠ 0 := fun h => hns3 (Nat.dvd_of_mod_eq_zero h)
    have hp3_1 : p % 3 = 1 := by omega
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hqk : quickOk p = true := quickOk_of_prime_ge17 hp_pr hp17
  unfold checkExcOne at hchk
  have h1 : ¬ (SIG3 * curSig <= exc) := by omega
  have h2 : ¬ ((SIG3 * curSig - exc) % d != 0) := by simp [hmod0]
  have h3 : (decide (p < pMin) || decide (curM * p > MAX_M) || p % 6 != 1 || !quickOk p) = false := by
    have ha : decide (p < pMin) = false := decide_eq_false (not_lt.mpr hp_ge)
    have hb : decide (curM * p > MAX_M) = false := decide_eq_false (not_lt.mpr hmax)
    simp [ha, hb, hp6, hqk]
  simp only [h1, ite_false, h2, hdiv] at hchk
  simp only [h3, Bool.false_eq_true, ite_false] at hchk

private lemma checkLeafPow_sound {curM curSig p e : ℕ}
    (hp1 : 1 ≤ p) (hns3 : ¬ 3 ∣ sigPow p e)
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
      simp only [hmod3, Bool.false_eq_true, ite_false, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hok
      rcases hok with h1 | h2 <;> omega
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkLeafPow_sound hp1 hns3 hmax hab hsmall fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLeafHigh_sound {curM curSig p e : ℕ}
    (hp_pr : p.Prime) (hp17 : 17 ≤ p) (he2 : 2 ≤ e)
    (hns3 : ¬ 3 ∣ sigPow p e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + 22) :
    ∀ fuel q, Odd q → q ≤ p → Odd p →
      checkLeafHigh curM curSig q fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLeafHigh] at hchk
  | fuel + 1, q, hq_odd, hqp, hp_odd, hchk => by
    unfold checkLeafHigh at hchk
    have hq2_le : q * q ≤ p ^ e := by
      have h1 : q * q ≤ p * p := Nat.mul_le_mul hqp hqp
      have h2 : p * p = p ^ 2 := by rw [pow_two]
      have h3 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp_pr.pos he2
      omega
    have hle : curM * q * q ≤ MAX_M := by
      have : curM * q * q = curM * (q * q) := by ring
      rw [this]
      exact (Nat.mul_le_mul_left curM hq2_le).trans hmax
    have hnot : ¬ (curM * q * q > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge17 hp_pr hp17
      simp only [hqk, ite_true] at hok
      have h2eq : q * q = q ^ 2 := by rw [pow_two]
      have hs2eq : 1 + q + q * q = sigPow q 2 := (sigPow_two q).symm
      rw [hs2eq, h2eq] at hok
      exact checkLeafPow_sound hp_pr.pos hns3 hmax hab hsmall 16 2 (by decide) he2 hok
    · have hq2_le_p : q + 2 ≤ p := by
        obtain ⟨t1, ht1⟩ := hq_odd
        obtain ⟨t2, ht2⟩ := hp_odd
        omega
      have hq2_odd : Odd (q + 2) := by
        obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLeafHigh_sound hp_pr hp17 he2 hns3 hmax hab hsmall fuel (q + 2) hq2_odd hq2_le_p hp_odd hrec

private lemma checkPow_sound {rem p curM curSig e : ℕ} {f : ℕ → ℕ → Bool}
    {xs : List (ℕ × ℕ)}
    (hp1 : 1 ≤ p) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (hlen : xs.length = rem - 1) (htv : TailValid (p + 2) xs)
    (hns3 : ¬ 3 ∣ sigPow p e)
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
      simp only [hmod3, Bool.false_eq_true, ite_false, hpref, ite_true] at hok
      exact hf hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkPow_sound hp1 hp_odd hp5 hlen htv hns3 hmax hpref hf fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLoop_sound {rem curM curSig p e : ℕ} {xs : List (ℕ × ℕ)}
    {f : ℕ → ℕ → ℕ → Bool}
    (hrem : 2 ≤ rem) (hlen : xs.length = rem - 1)
    (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p) (he : 0 < e)
    (hns3 : ¬ 3 ∣ sigPow p e) (htv : TailValid (p + 2) xs)
    (hmax : curM * (p ^ e * listProd xs) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p ^ e * listProd xs)) < SIG3 * (curSig * (sigPow p e * listSig xs)))
    (hpref : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e))
    (hf : f (p + 2) (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel q, Odd q → 5 ≤ q → q ≤ p →
      checkLoop rem q curM curSig (SIG3 * curSig) (2 * P3 * curM) f fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLoop] at hchk
  | fuel + 1, q, hq_odd, hq5, hqp, hchk => by
    unfold checkLoop at hchk
    have htv_q : TailValid q ((p, e) :: xs) := ⟨hqp, hp_pr, hp_odd, he, hns3, htv⟩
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
      have hprod_pos : 0 < p ^ e * listProd xs :=
        Nat.mul_pos (pow_pos hp_pr.pos e) (listProd_pos htv)
      have h3 : (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem) <
          (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by
        calc (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem)
            = (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem := by ring
          _ < (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := h1
          _ = (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) := by ring
          _ ≤ (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := h2
          _ = (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum q rem <= (2 * P3 * curM) * tailUbDen q rem) := by
      omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge17 hp_pr hp17
      simp only [hqk, ite_true] at hok
      have h1eq : q = q ^ 1 := (pow_one q).symm
      have hs1eq : 1 + q = sigPow q 1 := (sigPow_one q).symm
      rw [h1eq, ← h1eq] at hok
      have hchk_pow : checkPow rem q curM curSig (q ^ 1) (sigPow q 1) (f (q + 2)) 16 = true := by
        simpa [pow_one, sigPow_one] using hok
      have hmax' : curM * q ^ e * listProd xs ≤ MAX_M := by rwa [mul_assoc]
      exact checkPow_sound hp_pr.pos hp_odd (by omega) hlen htv hns3 hmax' hpref hf 16 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by
        obtain ⟨t1, ht1⟩ := hq_odd
        obtain ⟨t2, ht2⟩ := hp_odd
        omega
      have hq2_odd : Odd (q + 2) := by
        obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLoop_sound hrem hlen hp_pr hp17 hp_odd he hns3 htv hmax hab hpref hf fuel (q + 2) hq2_odd (by omega) hq2_le hrec

private lemma checkBox_sound :
    ∀ rem pMin curM curSig (xs : List (ℕ × ℕ)),
      checkBox rem pMin curM curSig = true →
      Odd pMin → 17 ≤ pMin → xs.length = rem → TailValid pMin xs →
      curM * listProd xs ≤ MAX_M →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      (SIG3 * (curSig * listSig xs) = 2 * P3 * (curM * listProd xs) + 2 ∨
       SIG3 * (curSig * listSig xs) = 2 * P3 * (curM * listProd xs) + 22) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False
  | 0, _, _, _, _, hchk, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 1, pMin, curM, curSig, xs, hchk, hodd, h17, hlen, htv, hmax, hab, hexc, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, _ | _⟩
    · simp at hlen
    · obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, _⟩ := htv
      have hmin_le : tailMinProd pMin 1 ≤ p ^ e * 1 := by
        simpa [listProd] using tailMinProd_le_listProd hodd (by omega) (show TailValid pMin [(p, e)] from ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, trivial⟩)
      have hle : curM * tailMinProd pMin 1 ≤ MAX_M := by
        have hlp : listProd [(p, e)] = p ^ e * 1 := rfl
        rw [hlp] at hmax
        exact (Nat.mul_le_mul_left curM hmin_le).trans hmax
      have hnot1 : ¬ (curM * tailMinProd pMin 1 > MAX_M) := by omega
      have hub : listSig [(p, e)] * tailUbDen pMin 1 < listProd [(p, e)] * tailUbNum pMin 1 :=
        tailUb_strict hodd (by omega) ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, trivial⟩ (by simp)
      have hub_gt : (2 * P3 * curM) * tailUbDen pMin 1 < (SIG3 * curSig) * tailUbNum pMin 1 := by
        have hden_pos : 0 < tailUbDen pMin 1 := tailUbDen_pos pMin 1 (by omega)
        have hprod_pos : 0 < listProd [(p, e)] := listProd_pos ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, trivial⟩
        have h1 : (2 * P3 * curM) * listProd [(p, e)] * tailUbDen pMin 1 <
            (SIG3 * curSig) * listSig [(p, e)] * tailUbDen pMin 1 := by
          have : 2 * P3 * (curM * listProd [(p, e)]) = (2 * P3 * curM) * listProd [(p, e)] := by ring
          have : SIG3 * (curSig * listSig [(p, e)]) = (SIG3 * curSig) * listSig [(p, e)] := by ring
          nlinarith
        have h2 : (SIG3 * curSig) * (listSig [(p, e)] * tailUbDen pMin 1) ≤
            (SIG3 * curSig) * (listProd [(p, e)] * tailUbNum pMin 1) :=
          Nat.mul_le_mul_left _ hub.le
        have h3 : listProd [(p, e)] * ((2 * P3 * curM) * tailUbDen pMin 1) <
            listProd [(p, e)] * ((SIG3 * curSig) * tailUbNum pMin 1) := by
          calc listProd [(p, e)] * ((2 * P3 * curM) * tailUbDen pMin 1)
              = (2 * P3 * curM) * listProd [(p, e)] * tailUbDen pMin 1 := by ring
            _ < (SIG3 * curSig) * listSig [(p, e)] * tailUbDen pMin 1 := h1
            _ = (SIG3 * curSig) * (listSig [(p, e)] * tailUbDen pMin 1) := by ring
            _ ≤ (SIG3 * curSig) * (listProd [(p, e)] * tailUbNum pMin 1) := h2
            _ = listProd [(p, e)] * ((SIG3 * curSig) * tailUbNum pMin 1) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum pMin 1 <= (2 * P3 * curM) * tailUbDen pMin 1) := by
        omega
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] [(p, e)] rfl (by simp)
        simpa [listProd, listSig] using h
      have hnot3 : ¬ (2 * P3 * curM <= SIG3 * curSig) := by omega
      unfold checkBox at hchk
      simp only [hnot1, hnot2, hnot3, ite_false, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hchk2, hchk22⟩, hchkHigh⟩
      have hlp : listProd [(p, e)] = p ^ e := by simp [listProd]
      have hls : listSig [(p, e)] = sigPow p e := by simp [listSig]
      rw [hlp] at hmax hab hexc
      rw [hls] at hab hexc
      by_cases he1 : e = 1
      · subst he1
        rw [pow_one] at hmax hab hexc
        rcases hexc with h2 | h22
        · exact checkExcOne_sound hchk2 rfl hpref0 hp_ge hp_pr (by omega) hp_odd hns3 hmax h2
        · exact checkExcOne_sound hchk22 rfl hpref0 hp_ge hp_pr (by omega) hp_odd hns3 hmax h22
      · have hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + 22 := by
          rcases hexc with h2 | h22 <;> omega
        exact checkLeafHigh_sound hp_pr (by omega) (by omega) hns3 hmax hab hsmall 500 pMin hodd hp_ge hp_odd hchkHigh
    · simp at hlen
  | rem + 2, pMin, curM, curSig, xs, hchk, hodd, h17, hlen, htv, hmax, hab, hexc, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, ys⟩
    · simp at hlen
    · obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, htv_ys⟩ := htv
      have hys_len : ys.length = rem + 1 := by simp at hlen; omega
      have hmin_le : tailMinProd pMin (rem + 2) ≤ listProd ((p, e) :: ys) := by
        rw [← hlen]
        exact tailMinProd_le_listProd hodd (by omega) ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, htv_ys⟩
      have hle : curM * tailMinProd pMin (rem + 2) ≤ MAX_M :=
        (Nat.mul_le_mul_left curM hmin_le).trans hmax
      have hnot1 : ¬ (curM * tailMinProd pMin (rem + 2) > MAX_M) := by omega
      have hub : listSig ((p, e) :: ys) * tailUbDen pMin (rem + 2) <
          listProd ((p, e) :: ys) * tailUbNum pMin (rem + 2) := by
        rw [← hlen]
        exact tailUb_strict hodd (by omega) ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, htv_ys⟩ (by simp)
      have hub_gt : (2 * P3 * curM) * tailUbDen pMin (rem + 2) <
          (SIG3 * curSig) * tailUbNum pMin (rem + 2) := by
        have hden_pos : 0 < tailUbDen pMin (rem + 2) := tailUbDen_pos pMin (rem + 2) (by omega)
        have hprod_pos : 0 < listProd ((p, e) :: ys) :=
          listProd_pos ⟨hp_ge, hp_pr, hp_odd, he_pos, hns3, htv_ys⟩
        have h1 : (2 * P3 * curM) * listProd ((p, e) :: ys) * tailUbDen pMin (rem + 2) <
            (SIG3 * curSig) * listSig ((p, e) :: ys) * tailUbDen pMin (rem + 2) := by
          have : 2 * P3 * (curM * listProd ((p, e) :: ys)) = (2 * P3 * curM) * listProd ((p, e) :: ys) := by ring
          have : SIG3 * (curSig * listSig ((p, e) :: ys)) = (SIG3 * curSig) * listSig ((p, e) :: ys) := by ring
          nlinarith
        have h2 : (SIG3 * curSig) * (listSig ((p, e) :: ys) * tailUbDen pMin (rem + 2)) ≤
            (SIG3 * curSig) * (listProd ((p, e) :: ys) * tailUbNum pMin (rem + 2)) :=
          Nat.mul_le_mul_left _ hub.le
        have h3 : listProd ((p, e) :: ys) * ((2 * P3 * curM) * tailUbDen pMin (rem + 2)) <
            listProd ((p, e) :: ys) * ((SIG3 * curSig) * tailUbNum pMin (rem + 2)) := by
          calc listProd ((p, e) :: ys) * ((2 * P3 * curM) * tailUbDen pMin (rem + 2))
              = (2 * P3 * curM) * listProd ((p, e) :: ys) * tailUbDen pMin (rem + 2) := by ring
            _ < (SIG3 * curSig) * listSig ((p, e) :: ys) * tailUbDen pMin (rem + 2) := h1
            _ = (SIG3 * curSig) * (listSig ((p, e) :: ys) * tailUbDen pMin (rem + 2)) := by ring
            _ ≤ (SIG3 * curSig) * (listProd ((p, e) :: ys) * tailUbNum pMin (rem + 2)) := h2
            _ = listProd ((p, e) :: ys) * ((SIG3 * curSig) * tailUbNum pMin (rem + 2)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum pMin (rem + 2) <=
          (2 * P3 * curM) * tailUbDen pMin (rem + 2)) := by omega
      unfold checkBox at hchk
      simp only [hnot1, hnot2, ite_false] at hchk
      have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
      have hpref1 : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e) := by
        have h := hpref_all [(p, e)] ys rfl hys_ne
        simpa [listProd, listSig] using h
      refine checkLoop_sound (by omega) (by omega) hp_pr (by omega) hp_odd he_pos hns3 htv_ys
        hmax hab hpref1 ?_ 500 pMin hodd (by omega) hp_ge hchk
      intro hsub_chk
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      have hmax' : curM * p ^ e * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax
      have hab' : 2 * P3 * (curM * p ^ e * listProd ys) < SIG3 * (curSig * sigPow p e * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab
      have hexc' : SIG3 * (curSig * sigPow p e * listSig ys) = 2 * P3 * (curM * p ^ e * listProd ys) + 2 ∨
          SIG3 * (curSig * sigPow p e * listSig ys) = 2 * P3 * (curM * p ^ e * listProd ys) + 22 := by
        simpa [listProd, listSig, mul_assoc] using hexc
      refine checkBox_sound (rem + 1) (p + 2) (curM * p ^ e) (curSig * sigPow p e) ys
        hsub_chk hodd2 (by omega) hys_len htv_ys hmax' hab' hexc' ?_
      intro pref suf hsplit hsuf
      have h := hpref_all ((p, e) :: pref) suf (by simp [hsplit]) hsuf
      simpa [listProd, listSig, mul_assoc] using h

private lemma checkFive_sound {f : ℕ → ℕ → Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hb_ev : Even b) (hns3_5 : ¬ 3 ∣ sigPow 5 b)
    (hlen : xs.length = 6) (htv : TailValid 17 xs)
    (hmax : 5 ^ b * listProd xs ≤ MAX_M)
    (hf : f (5 ^ b) (sigPow 5 b) = true → False) :
    ∀ fuel k, 1 ≤ k → 2 * k ≤ b →
      checkFive f (5 ^ (2 * k)) (sigPow 5 (2 * k)) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkFive] at hchk
  | fuel + 1, k, hk1, hkb, hchk => by
    unfold checkFive at hchk
    have hpow_le : 5 ^ (2 * k) ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hkb
    have hmin : tailMinProd 17 6 ≤ listProd xs := by
      rw [← hlen]
      exact tailMinProd_le_listProd ⟨8, rfl⟩ (by decide) htv
    have hle : 5 ^ (2 * k) * tailMinProd 17 6 ≤ MAX_M :=
      (Nat.mul_le_mul hpow_le hmin).trans hmax
    have hnot : ¬ (5 ^ (2 * k) * tailMinProd 17 6 > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hkeq : 2 * k = b
    · rw [hkeq] at hok
      have hmod3 : (sigPow 5 b % 3 == 0) = false :=
        beq_false_of_ne (fun h0 => hns3_5 (Nat.dvd_of_mod_eq_zero h0))
      simp only [hmod3, Bool.false_eq_true, ite_false] at hok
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
      exact checkFive_sound ⟨t, ht⟩ hns3_5 hlen htv hmax hf
        fuel (k + 1) (by omega) hk_next hrec

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5dvd h7ndvd ha14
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
  have h3a_eq : 3 ^ a = P3 := by rw [ha14]; norm_num [P3]
  have h3am_eq : 3 ^ (a - 1) = P3_PREV := by rw [ha14]; norm_num [P3_PREV]
  have hsig3a_eq : sigma (3 ^ a) = SIG3 := by rw [ha14]; exact sigma_three_pow_14
  have hsig3am_eq : sigma (3 ^ (a - 1)) = SIG3_PREV := by rw [ha14]; exact sigma_three_pow_13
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
  have hm_card : m.primeFactors.card = 7 := by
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
  have hq_card : q.primeFactors.card = 6 := by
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
  have hm_mem_n : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    refine ⟨dvd_mul_left m (3 ^ a), ?_⟩
    have h3a_gt1 : 1 < 3 ^ a := by rw [h3a_eq]; norm_num [P3]
    exact lt_mul_of_one_lt_left hm_pos h3a_gt1
  have hsigm_lt : sigma m < 2 * m := sigma_deficient_iff.mp (hdef _ hm_mem_n)
  have hex_lt_2m : excess < 2 * m := hex_lt_sigm.trans hsigm_lt
  -- Extract the 6 sorted primes of q: p1 < p2 < p3 < p4 < p5 < p6
  let L := q.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = 6 := by simp [L, Finset.length_sort, hq_card]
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
  rcases hL_eq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hL_eq] at hL_len; simp at hL_len; done)
  rw [hL_eq] at hL_sort hL_mem hL_ge11 hL_prod_dvd hL_mem_iff
  have hp1_ge : 11 ≤ p1 := hL_ge11 p1 (by simp)
  have hlt12 : p1 < p2 := (List.pairwise_cons.mp hL_sort).1 p2 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 p3 (by simp)
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).1 p4 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).1 p5 (by simp)
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).2).1 p6 (by simp)
  have hp1_mem : p1 ∈ q.primeFactors := hL_mem p1 (by simp)
  have hp6_mem : p6 ∈ q.primeFactors := hL_mem p6 (by simp)
  have hp1_dvd_q : p1 ∣ q := Nat.dvd_of_mem_primeFactors hp1_mem
  have hp6_dvd_q : p6 ∣ q := Nat.dvd_of_mem_primeFactors hp6_mem
  have hp_prod_dvd : p1 * p2 * p3 * p4 * p5 * p6 ∣ q := by
    simpa [List.prod_cons, mul_assoc] using hL_prod_dvd
  have hq_le_max : 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) ≤ m := by
    rw [hmq]
    exact Nat.mul_le_mul_left (5 ^ b) (Nat.le_of_dvd hq_pos hp_prod_dvd)
  have hq_min_p1 : ∀ p ∈ q.primeFactors, p1 ≤ p := by
    intro p hp
    rw [hL_mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hq_max_p6 : ∀ p ∈ q.primeFactors, p ≤ p6 := by
    intro p hp
    rw [hL_mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Upper bound p1 ≤ 100 from 4 * m < 3 * sigma m
  have hp1_le : p1 ≤ 100 := by
    by_contra hgt
    have hp1_100 : 100 ≤ p1 := by omega
    have hsig5 : sigma (5 ^ b) * 4 < 5 ^ b * 5 := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 5)]
      exact sigPow_mul_pred_lt (by decide) (le_refl 5)
    have hsigq := sigma_prod_bound_q hq_ne (by omega) hq_min_p1
    rw [hq_card] at hsigq
    have hsigm : sigma m = sigma (5 ^ b) * sigma q := by
      rw [hmq, sigma_mul_of_coprime hcop5q]
    have h1 : sigma m * (4 * (p1 - 1) ^ 6) < m * (5 * p1 ^ 6) := by
      have hpos : 0 < q * p1 ^ 6 := Nat.mul_pos hq_pos (pow_pos (by omega) 6)
      have hmul : (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 6) < (5 ^ b * 5) * (q * p1 ^ 6) := by
        calc (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 6)
            ≤ (sigma (5 ^ b) * 4) * (q * p1 ^ 6) := Nat.mul_le_mul_left _ hsigq
          _ < (5 ^ b * 5) * (q * p1 ^ 6) := Nat.mul_lt_mul_of_pos_right hsig5 hpos
      rw [hsigm, hmq]
      calc sigma (5 ^ b) * sigma q * (4 * (p1 - 1) ^ 6)
          = (sigma (5 ^ b) * 4) * (sigma q * (p1 - 1) ^ 6) := by ring
        _ < (5 ^ b * 5) * (q * p1 ^ 6) := hmul
        _ = 5 ^ b * q * (5 * p1 ^ 6) := by ring
    have h2 : 16 * (p1 - 1) ^ 6 < 15 * p1 ^ 6 := by
      have h4p : 0 < 4 * (p1 - 1) ^ 6 := Nat.mul_pos (by decide) (pow_pos (by omega) 6)
      have h3 : m * (16 * (p1 - 1) ^ 6) < m * (15 * p1 ^ 6) := by
        calc m * (16 * (p1 - 1) ^ 6) = (4 * m) * (4 * (p1 - 1) ^ 6) := by ring
          _ < (3 * sigma m) * (4 * (p1 - 1) ^ 6) := Nat.mul_lt_mul_of_pos_right h4m_lt h4p
          _ = 3 * (sigma m * (4 * (p1 - 1) ^ 6)) := by ring
          _ < 3 * (m * (5 * p1 ^ 6)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = m * (15 * p1 ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨t, ht⟩ : ∃ t, p1 = t + 100 := ⟨p1 - 100, by omega⟩
    have hsub : p1 - 1 = t + 99 := by omega
    rw [hsub, ht] at h2
    have hpoly : 15 * (t + 100) ^ 6 ≤ 16 * (t + 99) ^ 6 := by
      have hdiff : 16 * (t + 99) ^ 6 = 15 * (t + 100) ^ 6 +
          (63682390416 + 12950447904 * t + 554304240 * t ^ 2 +
           10495680 * t ^ 3 + 102240 * t ^ 4 + 504 * t ^ 5 + t ^ 6) := by ring
      omega
    omega
  -- Split on 3 ∣ sigma m
  by_cases h3sig : 3 ∣ sigma m
  · -- BRANCH 1: 3 ∣ sigma m => Pure algebraic proof via covers_of_goodDiv!
    have h3_dvd_sig_n : 3 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h3sig _
    have h3_dvd_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3dvd 2
    have h3_dvd_ex : 3 ∣ excess := Nat.dvd_sub h3_dvd_sig_n h3_dvd_2n
    obtain ⟨k_ex, hk_ex⟩ := h3_dvd_ex
    set k0 := 4 * 3 ^ (a - 1) - 1 with hk0_def
    have hk0_eq : k0 = 6377291 := by
      rw [hk0_def, h3am_eq]; norm_num [P3_PREV]
    -- Lower bounds on p2..p5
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
    have h5b_ge5 : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
    have hd4_ge : 46189 ≤ p1 * p2 * p3 * p4 := by
      have h12 : 11 * 13 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge hp2_ge
      have h123 : 11 * 13 * 17 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 hp3_ge
      have h1234 : 11 * 13 * 17 * 19 ≤ p1 * p2 * p3 * p4 := Nat.mul_le_mul h123 hp4_ge
      exact le_trans (by norm_num) h1234
    have hd5_ge : 1062347 ≤ p1 * p2 * p3 * p4 * p5 :=
      le_trans (by norm_num) (Nat.mul_le_mul hd4_ge hp5_ge)
    have hp5_le : p5 ≤ 31000 := by
      by_contra hgt
      have h56 : 31000 * 31000 < p5 * p6 := Nat.mul_lt_mul'' (by omega) (by omega)
      have h1 : 5 * (46189 * (31000 * 31000)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := by
        have hstep1 : 46189 * (31000 * 31000) < 46189 * (p5 * p6) :=
          Nat.mul_lt_mul_of_pos_left h56 (by decide)
        have hstep2 : 46189 * (p5 * p6) ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
          have : p1 * p2 * p3 * p4 * p5 * p6 = (p1 * p2 * p3 * p4) * (p5 * p6) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hd4_ge
        calc 5 * (46189 * (31000 * 31000)) < 5 * (p1 * p2 * p3 * p4 * p5 * p6) :=
              Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hstep1 hstep2) (by decide)
          _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul_right _ h5b_ge5
      have hbig : MAX_M < 5 * (46189 * (31000 * 31000)) := by norm_num [MAX_M]
      omega
    have hp6_le : p6 ≤ p1 * k0 := by
      by_contra hgt
      have h11k0 : 11 * k0 < p6 := by
        have : 11 * k0 ≤ p1 * k0 := Nat.mul_le_mul_right k0 hp1_ge
        omega
      have h1 : 5 * (1062347 * (11 * k0)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := by
        have hstep1 : 1062347 * (11 * k0) < 1062347 * p6 :=
          Nat.mul_lt_mul_of_pos_left h11k0 (by decide)
        have hstep2 : 1062347 * p6 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
          Nat.mul_le_mul_right p6 hd5_ge
        calc 5 * (1062347 * (11 * k0)) < 5 * (p1 * p2 * p3 * p4 * p5 * p6) :=
              Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hstep1 hstep2) (by decide)
          _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul_right _ h5b_ge5
      have hbig : MAX_M < 5 * (1062347 * (11 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
      omega
    -- Write m = 5 * 5^r5 * M_even where M_even = 5^(b - 1 - r5) * q
    set r5 := (b - 1) % 2
    set b_ev := b - 1 - r5
    have hr5_le : r5 ≤ 1 := by omega
    have h5r5_le : 5 ^ r5 ≤ 5 := by
      interval_cases r5 <;> norm_num
    have hb_split : b = 1 + r5 + b_ev := by omega
    have hb_ev_even : Even b_ev := ⟨(b - 1) / 2, by omega⟩
    set Meven := 5 ^ b_ev * q
    have hMeven_pos : 0 < Meven := Nat.mul_pos (pow_pos (by decide : 0 < 5) b_ev) hq_pos
    have hm_Meven : m = 5 * 5 ^ r5 * Meven := by
      rw [hmq, hb_split, pow_add, pow_add, pow_one]
      ring
    have hMeven_not3 : ¬ 3 ∣ Meven := by
      intro h3
      have h3m : 3 ∣ m := h3.trans ⟨5 * 5 ^ r5, by rw [mul_comm]; exact hm_Meven⟩
      exact hm_not3 h3m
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
    -- Split on whether p6 ≤ k0
    by_cases hp6_k0 : p6 ≤ k0
    · set D := Meven / p1
      have hp1_Meven : p1 ∣ Meven := hp1_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
      have hMeven_D : Meven = p1 * D := (Nat.mul_div_cancel' hp1_Meven).symm
      have hD_pos : 0 < D := by
        by_contra h0
        have : D = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hMeven_D
        omega
      have hD_lt : D < Meven := by rw [hMeven_D]; exact lt_mul_of_one_lt_left hD_pos (by omega)
      have hD_not3 : ¬ 3 ∣ D := fun h => hMeven_not3 (h.trans ⟨p1, by rw [mul_comm]; exact hMeven_D⟩)
      have hD_ev5 : Even (D.factorization 5) := by
        have hp1_ne5 : p1 ≠ 5 := by omega
        have hfac : Meven.factorization 5 = D.factorization 5 := by
          rw [hMeven_D, Nat.factorization_mul (by omega) hD_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun h => hp1_ne5 ((Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors hp1_mem)).mp h).symm),
            zero_add]
        rw [← hfac, hMeven_v5]
        exact hb_ev_even
      have hD_pf : ∀ p ∈ D.primeFactors, p ≠ 5 → p ≤ k0 := by
        intro p hp hp5
        have hpM : p ∈ Meven.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hMeven_D⟩, hMeven_pos.ne'⟩
        exact (hq_max_p6 p (hMeven_pf p hpM hp5)).trans hp6_k0
      obtain ⟨A, hA_dvd, hA_cov⟩ := covers_of_goodDiv (by omega : 1 ≤ a) (by rw [← hk0_def, hk0_eq]; decide) D
        ⟨hD_pos, hD_not3, hD_ev5, hD_pf⟩
      have hm_le_D : m ≤ 2500 * D := by
        rw [hm_Meven, hMeven_D]
        have h1 : 5 * 5 ^ r5 * p1 ≤ 2500 := by
          have h55 : 5 * 5 ^ r5 ≤ 25 := Nat.mul_le_mul_left 5 h5r5_le
          exact (Nat.mul_le_mul h55 hp1_le).trans (by norm_num)
        calc 5 * 5 ^ r5 * (p1 * D) = (5 * 5 ^ r5 * p1) * D := by ring
          _ ≤ 2500 * D := Nat.mul_le_mul_right D h1
      have hk_ex_le : k_ex ≤ D * k0 := by
        have h1 : 3 * k_ex < 2 * m := by omega
        have h2 : 2 * m ≤ 5000 * D := by omega
        have h3 : 5000 * D ≤ 3 * (D * k0) := by rw [hk0_eq]; omega
        omega
      obtain ⟨s, hs_sub, hs_sum⟩ := hA_cov k_ex hk_ex_le
      have hA_prop : A ⊆ n.properDivisors := by
        intro z hz
        rw [Nat.mem_properDivisors]
        have hzd := hA_dvd z hz
        have hD_dvd_m : 5 * D ∣ m := by
          rw [hm_Meven, hMeven_D]
          exact ⟨5 ^ r5 * p1, by ring⟩
        have hD_lt_m : 5 * D < m := by
          rw [hm_Meven]
          have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
          have h2 : 5 * D < 5 * Meven := Nat.mul_lt_mul_of_pos_left hD_lt (by decide)
          have h3 : 5 * Meven ≤ 5 * 5 ^ r5 * Meven := by
            calc 5 * Meven = 5 * 1 * Meven := by ring
              _ ≤ 5 * 5 ^ r5 * Meven := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h1)
          omega
        refine ⟨hzd.trans ?_, ?_⟩
        · rw [hnm]; calc 3 ^ a * 5 * D = 3 ^ a * (5 * D) := by ring
            _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ hD_dvd_m
        · have hz_le : z ≤ 3 ^ a * 5 * D := Nat.le_of_dvd (by positivity) hzd
          have hlt : 3 ^ a * 5 * D < 3 ^ a * m := by
            rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hD_lt_m (by positivity)
          rw [hnm]; omega
      exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA_prop) (by omega) hab_ineq
    · -- Subcase k0 < p6: q.factorization p6 = 1!
      have hp6_gt : k0 < p6 := by omega
      have hq_fac6 : q.factorization p6 = 1 := by
        have hpos : 0 < q.factorization p6 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp6_mem))
        by_contra hne1
        have hge2 : 2 ≤ q.factorization p6 := by omega
        have hp6_sq : p1 * p2 * p3 * p4 * p5 * p6 ^ 2 ∣ q := by
          have hcop : Nat.Coprime (p1 * p2 * p3 * p4 * p5) (p6 ^ 2) := by
            have h6p : p6.Prime := Nat.prime_of_mem_primeFactors hp6_mem
            have hcp : ∀ r ∈ [p1, p2, p3, p4, p5], Nat.Coprime r p6 := by
              intro r hr
              have hrm : r ∈ q.primeFactors := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hL_mem _ (by simp)
              have hrne : r ≠ p6 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
              exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hrm) h6p).mpr hrne
            have c1 := hcp p1 (by simp)
            have c2 := hcp p2 (by simp)
            have c3 := hcp p3 (by simp)
            have c4 := hcp p4 (by simp)
            have c5 := hcp p5 (by simp)
            exact ((((c1.mul_left c2).mul_left c3).mul_left c4).mul_left c5).pow_right 2
          have hd1 : p1 * p2 * p3 * p4 * p5 ∣ q := (dvd_mul_right _ p6).trans hp_prod_dvd
          have hd2 : p6 ^ 2 ∣ q := (Nat.pow_dvd_pow p6 hge2).trans (Nat.ordProj_dvd q p6)
          exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
        have hle_m : 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 ^ 2) ≤ m := by
          rw [hmq]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hq_pos hp6_sq)
        have h1 : 5 * (1062347 * (k0 * k0)) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 ^ 2) := by
          have hk2 : k0 * k0 < p6 ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul'' hp6_gt hp6_gt
          have hs1 : 1062347 * (k0 * k0) < 1062347 * p6 ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hk2 (by decide)
          have hs2 : 1062347 * p6 ^ 2 ≤ p1 * p2 * p3 * p4 * p5 * p6 ^ 2 :=
            Nat.mul_le_mul_right _ hd5_ge
          calc 5 * (1062347 * (k0 * k0)) < 5 * (p1 * p2 * p3 * p4 * p5 * p6 ^ 2) :=
                Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
            _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 ^ 2) := Nat.mul_le_mul_right _ h5b_ge5
        have hbig : MAX_M < 5 * (1062347 * (k0 * k0)) := by rw [hk0_eq]; norm_num [MAX_M]
        omega
      set D0 := Meven / p6
      have hp6_Meven : p6 ∣ Meven := hp6_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
      have hMeven_D0 : Meven = p6 * D0 := (Nat.mul_div_cancel' hp6_Meven).symm
      have hD0_pos : 0 < D0 := by
        by_contra h0
        have : D0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hMeven_D0
        omega
      have hD0_lt : D0 < Meven := by rw [hMeven_D0]; exact lt_mul_of_one_lt_left hD0_pos (by omega)
      have hD0_not3 : ¬ 3 ∣ D0 := fun h => hMeven_not3 (h.trans ⟨p6, by rw [mul_comm]; exact hMeven_D0⟩)
      have hp6_pr : p6.Prime := Nat.prime_of_mem_primeFactors hp6_mem
      have hD0_not_p6 : ¬ p6 ∣ D0 := by
        intro hp6D0
        have hp6_sq_M : p6 ^ 2 ∣ Meven := by
          rw [hMeven_D0, pow_two]; exact Nat.mul_dvd_mul_left p6 hp6D0
        have hcop : Nat.Coprime (p6 ^ 2) (5 ^ b_ev) :=
          ((Nat.coprime_primes hp6_pr (by decide : Nat.Prime 5)).mpr (by omega)).pow _ _
        have hp6_sq_q : p6 ^ 2 ∣ q := hcop.dvd_mul_left.mp hp6_sq_M
        have h2le : 2 ≤ q.factorization p6 := by
          have := (hp6_pr.pow_dvd_iff_le_factorization hq_ne).mp hp6_sq_q
          exact this
        omega
      have hD0_ev5 : Even (D0.factorization 5) := by
        have hfac : Meven.factorization 5 = D0.factorization 5 := by
          rw [hMeven_D0, Nat.factorization_mul (by omega) hD0_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp6_pr).mp h; omega),
            zero_add]
        rw [← hfac, hMeven_v5]
        exact hb_ev_even
      have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 5 → p ≤ k0 := by
        intro p hp hp5
        have hpM : p ∈ Meven.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨p6, by rw [mul_comm]; exact hMeven_D0⟩, hMeven_pos.ne'⟩
        have hpq := hMeven_pf p hpM hp5
        have hp_ne6 : p ≠ p6 := fun h => hD0_not_p6 (h ▸ Nat.dvd_of_mem_primeFactors hp)
        rw [hL_mem_iff] at hpq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact (hp_ne6 rfl).elim
      obtain ⟨A0, hA0_dvd, hA0_cov⟩ := covers_of_goodDiv (by omega : 1 ≤ a) (by rw [← hk0_def, hk0_eq]; decide) D0
        ⟨hD0_pos, hD0_not3, hD0_ev5, hD0_pf⟩
      set D1 := Meven / p1
      have hp1_Meven : p1 ∣ Meven := hp1_dvd_q.trans (dvd_mul_left q (5 ^ b_ev))
      have hMeven_D1 : Meven = p1 * D1 := (Nat.mul_div_cancel' hp1_Meven).symm
      have hD1_pos : 0 < D1 := by
        by_contra h0
        have : D1 = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hMeven_D1
        omega
      have hD1_lt : D1 < Meven := by rw [hMeven_D1]; exact lt_mul_of_one_lt_left hD1_pos (by omega)
      have hp6_D1 : p6 ∣ D1 := by
        have hcop : Nat.Coprime p6 p1 :=
          (Nat.coprime_primes hp6_pr (Nat.prime_of_mem_primeFactors hp1_mem)).mpr (by omega)
        rw [hMeven_D1] at hp6_Meven
        exact hcop.dvd_mul_left.mp hp6_Meven
      let B := (baseSet a).image (fun x => D1 * x)
      have hdisj : Disjoint A0 B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        simp only [B, mem_image] at hzB
        obtain ⟨x, _, rfl⟩ := hzB
        have h1 : p6 ∣ 3 ^ a * 5 * D0 := (hp6_D1.trans (dvd_mul_right D1 x)).trans (hA0_dvd _ hzA)
        rcases hp6_pr.dvd_mul.mp h1 with h35 | hp6D0
        · rcases hp6_pr.dvd_mul.mp h35 with h3a | h5p
          · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 3)).mp (hp6_pr.dvd_of_dvd_pow h3a)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp6_pr (by decide : Nat.Prime 5)).mp h5p
            omega
        · exact hD0_not_p6 hp6D0
      have hov : D1 ≤ D0 * k0 + 1 := by
        have h1 : p1 * D1 = p6 * D0 := by rw [← hMeven_D1, hMeven_D0]
        have h2 : p6 * D0 ≤ (p1 * k0) * D0 := Nat.mul_le_mul_right D0 hp6_le
        have h3 : p1 * D1 ≤ p1 * (D0 * k0) := by
          calc p1 * D1 = p6 * D0 := h1
            _ ≤ (p1 * k0) * D0 := h2
            _ = p1 * (D0 * k0) := by ring
        have h4 : D1 ≤ D0 * k0 := Nat.le_of_mul_le_mul_left h3 (by omega)
        omega
      have hcov := covers_extend (by omega : 1 ≤ a) hD1_pos hA0_cov hdisj hov
      have hm_le_D1 : m ≤ 2500 * D1 := by
        rw [hm_Meven, hMeven_D1]
        have h1 : 5 * 5 ^ r5 * p1 ≤ 2500 := by
          have h55 : 5 * 5 ^ r5 ≤ 25 := Nat.mul_le_mul_left 5 h5r5_le
          exact (Nat.mul_le_mul h55 hp1_le).trans (by norm_num)
        calc 5 * 5 ^ r5 * (p1 * D1) = (5 * 5 ^ r5 * p1) * D1 := by ring
          _ ≤ 2500 * D1 := Nat.mul_le_mul_right D1 h1
      have hk_ex_le : k_ex ≤ D0 * k0 + D1 * k0 := by
        have h1 : 3 * k_ex < 2 * m := by omega
        have h2 : 2 * m ≤ 5000 * D1 := by omega
        have h3 : 5000 * D1 ≤ 3 * (D1 * k0) := by rw [hk0_eq]; omega
        omega
      obtain ⟨s, hs_sub, hs_sum⟩ := hcov k_ex hk_ex_le
      have hU_prop : A0 ∪ B ⊆ n.properDivisors := by
        intro z hz
        rw [Nat.mem_properDivisors]
        rcases mem_union.mp hz with hzA | hzB
        · have hzd := hA0_dvd z hzA
          have hD0_dvd_m : 5 * D0 ∣ m := by rw [hm_Meven, hMeven_D0]; exact ⟨5 ^ r5 * p6, by ring⟩
          have hD0_lt_m : 5 * D0 < m := by
            rw [hm_Meven]
            have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
            have h2 : 5 * D0 < 5 * Meven := Nat.mul_lt_mul_of_pos_left hD0_lt (by decide)
            have h3 : 5 * Meven ≤ 5 * 5 ^ r5 * Meven := by
              calc 5 * Meven = 5 * 1 * Meven := by ring
                _ ≤ 5 * 5 ^ r5 * Meven := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h1)
            omega
          refine ⟨hzd.trans ?_, ?_⟩
          · rw [hnm]; calc 3 ^ a * 5 * D0 = 3 ^ a * (5 * D0) := by ring
              _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ hD0_dvd_m
          · have hz_le : z ≤ 3 ^ a * 5 * D0 := Nat.le_of_dvd (by positivity) hzd
            have hlt : 3 ^ a * 5 * D0 < 3 ^ a * m := by
              rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hD0_lt_m (by positivity)
            rw [hnm]; omega
        · simp only [B, mem_image] at hzB
          obtain ⟨x, hx, rfl⟩ := hzB
          have hzd : D1 * x ∣ 3 ^ a * 5 * D1 := by
            rw [mul_comm]; exact Nat.mul_dvd_mul_right (mem_baseSet_dvd hx) D1
          have hD1_dvd_m : 5 * D1 ∣ m := by rw [hm_Meven, hMeven_D1]; exact ⟨5 ^ r5 * p1, by ring⟩
          have hD1_lt_m : 5 * D1 < m := by
            rw [hm_Meven]
            have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
            have h2 : 5 * D1 < 5 * Meven := Nat.mul_lt_mul_of_pos_left hD1_lt (by decide)
            have h3 : 5 * Meven ≤ 5 * 5 ^ r5 * Meven := by
              calc 5 * Meven = 5 * 1 * Meven := by ring
                _ ≤ 5 * 5 ^ r5 * Meven := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h1)
            omega
          refine ⟨hzd.trans ?_, ?_⟩
          · rw [hnm]; calc 3 ^ a * 5 * D1 = 3 ^ a * (5 * D1) := by ring
              _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ hD1_dvd_m
          · have hz_le : D1 * x ≤ 3 ^ a * 5 * D1 := Nat.le_of_dvd (by positivity) hzd
            have hlt : 3 ^ a * 5 * D1 < 3 ^ a * m := by
              rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hD1_lt_m (by positivity)
            rw [hnm]; omega
      exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hU_prop) (by omega) hab_ineq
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
      have hdvd_n : 3 ^ 14 * 5 ^ 2 * 11 ∣ n := by
        rw [hnm, ha14, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 14 * 5 ^ 2 * 11 = 3 ^ 14 * (5 ^ 2 * 11) := by ring
          _ ∣ 3 ^ 14 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h11)
      have hlt_n : 3 ^ 14 * 5 ^ 2 * 11 < n := by
        have hne_eq : 3 ^ 14 * 5 ^ 2 * 11 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 14 * 5 ^ 2 * 11).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 14 * 5 ^ 2 * 11).primeFactors ⊆ {3, 5, 11} := by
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
          rw [heq] at hcard_small
          omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef11 : sigma (3 ^ 14 * 5 ^ 2 * 11) < 2 * (3 ^ 14 * 5 ^ 2 * 11) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 14) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 14 * 5 ^ 2) 11 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 14).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_14, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
        show (11 : ℕ) = 11 ^ 1 by norm_num, sigma_prime_pow_eq (by decide : Nat.Prime 11) 1,
        sigPow_two, sigPow_one] at hdef11
      norm_num [SIG3] at hdef11
    have hq_not13 : ¬ 13 ∣ q := by
      intro h13
      have hdvd_n : 3 ^ 14 * 5 ^ 2 * 13 ∣ n := by
        rw [hnm, ha14, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 14 * 5 ^ 2 * 13 = 3 ^ 14 * (5 ^ 2 * 13) := by ring
          _ ∣ 3 ^ 14 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h13)
      have hlt_n : 3 ^ 14 * 5 ^ 2 * 13 < n := by
        have hne_eq : 3 ^ 14 * 5 ^ 2 * 13 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 14 * 5 ^ 2 * 13).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 14 * 5 ^ 2 * 13).primeFactors ⊆ {3, 5, 13} := by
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
          rw [heq] at hcard_small
          omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef13 : sigma (3 ^ 14 * 5 ^ 2 * 13) < 2 * (3 ^ 14 * 5 ^ 2 * 13) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 14) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 14 * 5 ^ 2) 13 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 14).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_14, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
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
      have hp6_p : p6.Prime := Nat.prime_of_mem_primeFactors hp6_mem
      have hp6_o : Odd p6 := hq_odd.of_dvd_nat hp6_dvd_q
      have hne33 : p6 ≠ 33 := by rintro rfl; norm_num at hp6_p
      have hne35 : p6 ≠ 35 := by rintro rfl; norm_num at hp6_p
      obtain ⟨t, ht⟩ := hp6_o; omega
    have h5b_ge25 : 25 ≤ 5 ^ b := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb_ge2
    have hprod5_ge : 6678299 ≤ p1 * p2 * p3 * p4 * p5 := by
      have h12 : 17 * 19 ≤ p1 * p2 := Nat.mul_le_mul hp1_17 hp2_19
      have h123 : 17 * 19 * 23 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 hp3_23
      have h1234 : 17 * 19 * 23 * 29 ≤ p1 * p2 * p3 * p4 := Nat.mul_le_mul h123 hp4_29
      have h12345 : 17 * 19 * 23 * 29 * 31 ≤ p1 * p2 * p3 * p4 * p5 := Nat.mul_le_mul h1234 hp5_31
      exact le_trans (by norm_num) h12345
    have hprod6_ge : 247097063 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
      le_trans (by norm_num) (Nat.mul_le_mul hprod5_ge hp6_37)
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
        have hsq_dvd : (p1 * p2 * p3 * p4 * p5 * p6) ^ 2 ∣ q := by
          have h1 : (∏ p ∈ q.primeFactors, p) ^ 2 = (p1 * p2 * p3 * p4 * p5 * p6) ^ 2 := by
            have h2 : ∏ p ∈ q.primeFactors, p = [p1, p2, p3, p4, p5, p6].prod := by
              have hnod : L.Nodup := q.primeFactors.sort_nodup (· ≤ ·)
              have hto : L.toFinset = q.primeFactors := q.primeFactors.sort_toFinset (· ≤ ·)
              rw [hL_eq] at hnod hto
              simpa [hto] using List.prod_toFinset id hnod
            rw [h2]; simp [List.prod_cons, mul_assoc]
          rw [← h1, ← Finset.prod_pow]
          have h3 : (∏ p ∈ q.primeFactors, p ^ 2) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
            Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hall_ge2 p hp))
          rwa [← Nat.prod_primeFactors_pow_factorization hq_ne] at h3
        have hle_sq : 25 * (247097063 * 247097063) ≤ m := by
          have h1 : 247097063 * 247097063 ≤ (p1 * p2 * p3 * p4 * p5 * p6) ^ 2 := by
            rw [pow_two]; exact Nat.mul_le_mul hprod6_ge hprod6_ge
          have h2 : (p1 * p2 * p3 * p4 * p5 * p6) ^ 2 ≤ q := Nat.le_of_dvd hq_pos hsq_dvd
          rw [hmq]; exact Nat.mul_le_mul h5b_ge25 (h1.trans h2)
        have hbig : MAX_M < 25 * (247097063 * 247097063) := by norm_num [MAX_M]
        omega
      have h2_sign : 2 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h2_sigm _
      exact Nat.dvd_sub h2_sign (dvd_mul_right 2 n)
    -- Split on whether excess ∈ {2, 22}
    by_cases hexc_bad : excess = 2 ∨ excess = 22
    · -- BRANCH 2B: excess ∈ {2, 22} => contradiction via checkCase2_ok!
      exfalso
      let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
      have hxs_len : xs.length = 6 := by simp [xs, Finset.length_sort, hq_card]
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
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)), ?_⟩
          rw [hq_fac_eq p hp]
          exact hns3_all p hpm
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
      have hchk5 : checkFive (checkBox 6 17) (5 ^ (2 * 1)) (sigPow 5 (2 * 1)) 12 = true := by
        simpa [pow_two, sigPow_two] using checkCase2_ok
      refine checkFive_sound hb_ev (hns3_all 5 h5_mem) hxs_len hxs_tv hmax_xs ?_ 12 1 (by decide) hb_ge2 hchk5
      intro hbox_ok
      refine checkBox_sound 6 17 (5 ^ b) (sigPow 5 b) xs hbox_ok ⟨8, rfl⟩ (by decide)
        hxs_len hxs_tv hmax_xs hab_xs hexc_xs ?_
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
    · -- BRANCH 2A: excess ∉ {2, 22} => Pure algebraic proof via baseSet2!
      push Not at hexc_bad
      by_cases hex_small : excess < 23
      · have hnot7 : excess ≠ 7 := by obtain ⟨t, ht⟩ := h2_dvd_ex; omega
        have hnot11 : excess ≠ 11 := by obtain ⟨t, ht⟩ := h2_dvd_ex; omega
        obtain ⟨s, hs_sub, hs_sum⟩ := reach2_base3 (by omega) hexc_bad.1 hnot7 hnot11 hexc_bad.2
        have hbase_prop : baseSet2 3 ⊆ n.properDivisors := by
          intro z hz
          have hz14 : z ∈ baseSet2 a := baseSet2_mono (by omega : 3 ≤ a) hz
          have hzd : z ∣ 3 ^ a * 25 := mem_baseSet2_dvd hz14
          have h25_dvd_m : 25 ∣ m := by
            rw [hmq]; exact (show 25 ∣ 5 ^ b by
              have : 25 = 5 ^ 2 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 5 hb_ge2).trans (dvd_mul_right _ _)
          have hq_gt1 : 1 < q := by
            have : p1 ≤ q := Nat.le_of_dvd hq_pos hp1_dvd_q
            omega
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
      · -- 23 ≤ excess < 2 * m: apply covers2_of_goodDiv2!
        have hp6_le : p6 ≤ 1300000 := by
          by_contra hgt
          have h1 : 25 * (6678299 * 1300000) < 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := by
            have hs1 : 6678299 * 1300000 < 6678299 * p6 :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            have hs2 : 6678299 * p6 ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
              Nat.mul_le_mul_right p6 hprod5_ge
            calc 25 * (6678299 * 1300000) < 25 * (p1 * p2 * p3 * p4 * p5 * p6) :=
                  Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
              _ ≤ 5 ^ b * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul_right _ h5b_ge25
          have hbig : MAX_M < 25 * (6678299 * 1300000) := by norm_num [MAX_M]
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
        have hp1_M3 : p1 ∣ M3 := hp1_dvd_q.trans (dvd_mul_left q (5 ^ b3))
        set D := M3 / p1
        have hM3_D : M3 = p1 * D := (Nat.mul_div_cancel' hp1_M3).symm
        have hD_pos : 0 < D := by
          by_contra h0
          have : D = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero] at hM3_D
          omega
        have hD_lt : D < M3 := by rw [hM3_D]; exact lt_mul_of_one_lt_left hD_pos (by omega)
        have hD_not3 : ¬ 3 ∣ D := by
          intro h3D
          have h3m : 3 ∣ m := h3D.trans (by rw [hm_M3, hM3_D]; exact ⟨25 * 5 ^ r5 * p1, by ring⟩)
          exact hm_not3 h3m
        have hD_3v5 : 3 ∣ D.factorization 5 := by
          have hM3_v5 : M3.factorization 5 = b3 := by
            rw [Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
              Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hq_not5, add_zero]
          have hp1_ne5 : p1 ≠ 5 := by omega
          have hfac : M3.factorization 5 = D.factorization 5 := by
            rw [hM3_D, Nat.factorization_mul (by omega) hD_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => hp1_ne5 ((Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors hp1_mem)).mp h).symm),
              zero_add]
          rw [← hfac, hM3_v5]
          exact hb3_dvd3
        have hD_pf : ∀ p ∈ D.primeFactors, p ≠ 5 → p ≤ 4000000 := by
          intro p hp hp5
          rw [Nat.mem_primeFactors] at hp
          have hpM3 : p ∣ M3 := hp.2.1.trans ⟨p1, by rw [mul_comm]; exact hM3_D⟩
          have hcop : Nat.Coprime p (5 ^ b3) :=
            ((Nat.coprime_primes hp.1 (by decide : Nat.Prime 5)).mpr hp5).pow_right b3
          have hpq : p ∈ q.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp.1, hcop.dvd_mul_left.mp hpM3, hq_ne⟩
          exact (hq_max_p6 p hpq).trans (by omega)
        have hBU : 23 * 4000000 + 23 ≤ 20 * 3 ^ a := by
          rw [h3a_eq]; norm_num [P3]
        obtain ⟨A, hA_dvd, hA_cov⟩ := covers2_of_goodDiv2 (by omega : 3 ≤ a) (by decide : 125 ≤ 4000000) hBU D
          ⟨hD_pos, hD_not3, hD_3v5, hD_pf⟩
        have hm_le_D : m ≤ 62500 * D := by
          rw [hm_M3, hM3_D]
          have h1 : 25 * 5 ^ r5 * p1 ≤ 62500 := by
            have h25r : 25 * 5 ^ r5 ≤ 625 := Nat.mul_le_mul_left 25 h5r5_le
            exact (Nat.mul_le_mul h25r hp1_le).trans (by norm_num)
          calc 25 * 5 ^ r5 * (p1 * D) = (25 * 5 ^ r5 * p1) * D := by ring
            _ ≤ 62500 * D := Nat.mul_le_mul_right D h1
        have hex_le_DU : excess ≤ D * (20 * 3 ^ a) := by
          have hU : 20 * 3 ^ a = 95659380 := by rw [h3a_eq]; norm_num [P3]
          rw [hU]
          omega
        obtain ⟨s, hs_sub, hs_sum⟩ := hA_cov excess (by omega) hex_le_DU
        have hA_prop : A ⊆ n.properDivisors := by
          intro z hz
          rw [Nat.mem_properDivisors]
          have hzd := hA_dvd z hz
          have hD_dvd_m : 25 * D ∣ m := by rw [hm_M3, hM3_D]; exact ⟨5 ^ r5 * p1, by ring⟩
          have hD_lt_m : 25 * D < m := by
            rw [hm_M3]
            have h1 : 1 ≤ 5 ^ r5 := pow_pos (by decide : 0 < 5) r5
            have h2 : 25 * D < 25 * M3 := Nat.mul_lt_mul_of_pos_left hD_lt (by decide)
            have h3 : 25 * M3 ≤ 25 * 5 ^ r5 * M3 := by
              calc 25 * M3 = 25 * 1 * M3 := by ring
                _ ≤ 25 * 5 ^ r5 * M3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 h1)
            omega
          refine ⟨hzd.trans ?_, ?_⟩
          · rw [hnm]; calc 3 ^ a * 25 * D = 3 ^ a * (25 * D) := by ring
              _ ∣ 3 ^ a * m := Nat.mul_dvd_mul_left _ hD_dvd_m
          · have hz_le : z ≤ 3 ^ a * 25 * D := Nat.le_of_dvd (by positivity) hzd
            have hlt : 3 ^ a * 25 * D < 3 ^ a * m := by
              rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hD_lt_m (by positivity)
            rw [hnm]; omega
        exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA_prop) hs_sum hab_ineq

end OMA.E470H4R1H2R1H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1.H3 :=
  OMA.E470H4R1H2R1H3.main_proof
