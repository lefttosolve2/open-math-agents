import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2_R1.H4.R1.H4.R1.H4.R1.H1

Let `n < 10 ^ 21` be an odd primitive abundant number with 9 distinct prime factors, `3 ^ 14 ‖ n`,
`¬ 5 ∣ n`, and `7 ∣ n`. Write `n = 3 ^ 14 * m` with `3 ∤ m`, and `m = 7 ^ b * q` with `7 ∤ q`,
so `q` has 7 distinct odd prime factors `11 ≤ p1 < p2 < ... < p7`.
From `4 * m < 3 * σ(m)` we get `p1 ≤ 52` (so `p1 ∈ {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}`)
and `p2 ≤ 157`, while `n < 10 ^ 21` gives `p7 ≤ 1000000`.

For `baseSetP p1 a := {3 ^ i, 7 * 3 ^ i, p1 * 3 ^ i : 0 ≤ i ≤ a}`:
1. A bitmask DP check (`checkBase4All_ok`) shows that for all 11 possible primes `p1`, `baseSetP p1 4`
   covers `[87, 2100]` as well as every even `k < 87` outside a tiny prime-specific exception list
   contained in `{2, 6, 14, 18, 26, 42, 54, 62, 86}`.
2. Ternary induction using digits `{0, 1, 8}` extends `[87, 2100]` to `[87, 2100 * 3 ^ 10]`.
   Since `87 * 1400000 + 87 ≤ 2100 * 3 ^ 10` and every prime `p_i ≤ 1000000 < 1400000`, a single
   divisor-chain covering lemma `coversP_of_goodDiv` covers `[87, 2 * m]`, proving `n.Pseudoperfect`
   whenever `excess ≥ 87`.
3. For even `excess < 87` in the exception list: `11 ∣ σ(3 ^ 14)` and `13 ∣ σ(3 ^ 14)` immediately
   rule out `p1 = 11` and `p1 = 13`, forcing `17 ≤ p1`. The remaining 9 exception values split into
   three modes: Mode 1 (`¬ 3 ∣ σ(m)`, `excess ∈ {2, 14, 26, 62, 86}`), Mode 2 (`¬ 7 ∣ σ(m)`,
   `excess ∈ {6, 18, 54}`), and Mode 3 (`excess = 42`, `p1 ∈ {19, 37, 43, 47}`). Using a tight
   AM-GM tail bound from `σ(n) ≤ 2 * n + 86` and `gcd(curM, curSig) ∣ excess`, three certified kernel
   branch-and-bound checks (`ok1`, `ok2`, `ok3`) refute all remaining cases.
-/

namespace OMA.E470C9N5P7A14

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 4782969                 -- 3 ^ 14
private def SIG3 : ℕ := 7174453               -- (3 ^ 15 - 1) / 2 = 11 ^ 2 * 13 * 4561
private def P3_PREV : ℕ := 1594323            -- 3 ^ 13
private def SIG3_PREV : ℕ := 2391484          -- (3 ^ 14 - 1) / 2
private def MAX_M : ℕ := 209075158128768      -- (10 ^ 21 - 1) / 3 ^ 14

private def sigPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * listProd xs

private def listSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => sigPow p e * listSig xs

private def TailValid (no3 no7 : Bool) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nextP, (p, e) :: xs =>
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧
    (no3 = true → ¬ 3 ∣ sigPow p e) ∧ (no7 = true → ¬ 7 ∣ sigPow p e) ∧
    TailValid no3 no7 (p + 2) xs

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
  have h1 : p ^ (e - 1) ≤ sigPow p (e - 1) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  omega

private lemma sigPow_ge_one_add_last {p k : ℕ} (hk : 1 ≤ k) :
    1 + p ^ k ≤ sigPow p k := by
  have h0 : 0 ∈ range (k + 1) := mem_range.mpr (by omega)
  have hk_mem : k ∈ range (k + 1) := mem_range.mpr (by omega)
  have hsub : ({0, k} : Finset ℕ) ⊆ range (k + 1) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p ^ i) hsub (fun _ _ _ => Nat.zero_le _)
  simpa [sigPow, Finset.sum_pair (by omega : (0 : ℕ) ≠ k)] using hle

private lemma sigPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigPow p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigPow]; omega
  | succ e ih =>
    rw [sigPow_succ, add_mul]
    have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p ^ (e + 1) * (p - 1 + 1) = p ^ (e + 2) := by rw [Nat.sub_add_cancel hp]; ring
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
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by rw [← pow_succ]; omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

private lemma two_dvd_sigPow_of_odd_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigPow p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    change 2 ∣ sigPow p 1
    rw [sigPow_one]; obtain ⟨t, rfl⟩ := hp; omega
  | succ k ih =>
    have hstep : sigPow p (2 * (k + 1) + 1) =
        sigPow p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, sigPow_succ, h2, sigPow_succ]; ring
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
    rw [← Finset.mul_prod_erase _ _ hp] at h1; exact h1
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
    | empty => intro _; simp [sigma]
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

/- ### Algebraic subset-sum covering via `baseSetP` (handles all `excess ≥ 87` and non-exception `excess < 87`) -/

private def baseSetP (p1 a : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i => 3 ^ i) ∪
  (range (a + 1)).image (fun i => 7 * 3 ^ i) ∪
  (range (a + 1)).image (fun i => p1 * 3 ^ i)

private lemma baseSetP_mono {p1 a b : ℕ} (hab : a ≤ b) : baseSetP p1 a ⊆ baseSetP p1 b := by
  intro x hx
  simp only [baseSetP, mem_union, mem_image, mem_range] at hx ⊢
  rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
  · exact Or.inr ⟨i, by omega, rfl⟩

private lemma mem_baseSetP_dvd {p1 a x : ℕ} (hx : x ∈ baseSetP p1 a) : x ∣ 3 ^ a * 7 * p1 := by
  simp only [baseSetP, mem_union, mem_image, mem_range] at hx
  rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ((Nat.pow_dvd_pow 3 (by omega : i ≤ a)).trans (dvd_mul_right _ 7)).trans (dvd_mul_right _ p1)
  · have h1 : 7 * 3 ^ i = 3 ^ i * 7 := by ring
    rw [h1]
    exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) 7).trans (dvd_mul_right _ p1)
  · have h1 : p1 * 3 ^ i = 3 ^ i * p1 := by ring
    have h2 : 3 ^ a * 7 * p1 = 3 ^ a * p1 * 7 := by ring
    rw [h1, h2]
    exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) p1).trans (dvd_mul_right _ 7)

private def ReachP (p1 a k : ℕ) : Prop :=
  ∃ s ⊆ baseSetP p1 a, ∑ x ∈ s, x = k

private lemma reachP_step {p1 a y d : ℕ} (hy : ReachP p1 a y)
    (hd : d = 0 ∨ d = 1 ∨ d = 8) : ReachP p1 (a + 1) (3 * y + d) := by
  obtain ⟨s, hs_sub, hs_sum⟩ := hy
  let s' : Finset ℕ := s.image (fun x => 3 * x)
  have hs'_sub : s' ⊆ baseSetP p1 (a + 1) := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxb := hs_sub hx
    simp only [baseSetP, mem_union, mem_image, mem_range] at hxb ⊢
    rcases hxb with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact Or.inl (Or.inl ⟨i + 1, by omega, by rw [pow_succ, mul_comm]⟩)
    · exact Or.inl (Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩)
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
  have hs'_sum : ∑ z ∈ s', z = 3 * y := by
    rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hs_sum]
  have hs'_dvd : ∀ z ∈ s', 3 ∣ z := by
    intro z hz; simp only [s', mem_image] at hz; obtain ⟨x, _, rfl⟩ := hz; exact dvd_mul_right 3 x
  have h1_mem : 1 ∈ baseSetP p1 (a + 1) := by
    simp only [baseSetP, mem_union, mem_image, mem_range]; exact Or.inl (Or.inl ⟨0, by omega, by simp⟩)
  have h7_mem : 7 ∈ baseSetP p1 (a + 1) := by
    simp only [baseSetP, mem_union, mem_image, mem_range]; exact Or.inl (Or.inr ⟨0, by omega, by simp⟩)
  have h1_not : 1 ∉ s' := fun h => by have := hs'_dvd 1 h; omega
  have h7_not : 7 ∉ s' := fun h => by have := hs'_dvd 7 h; omega
  rcases hd with rfl | rfl | rfl
  · exact ⟨s', hs'_sub, by omega⟩
  · refine ⟨insert 1 s', insert_subset h1_mem hs'_sub, ?_⟩
    rw [sum_insert h1_not, hs'_sum]; omega
  · refine ⟨insert 1 (insert 7 s'), insert_subset h1_mem (insert_subset h7_mem hs'_sub), ?_⟩
    have h1_not2 : 1 ∉ insert 7 s' := by simp only [mem_insert, not_or]; exact ⟨by decide, h1_not⟩
    rw [sum_insert h1_not2, sum_insert h7_not, hs'_sum]; omega

private def base4List (p1 : ℕ) : List ℕ :=
  [1, 3, 9, 27, 81, 7, 21, 63, 189, 567, p1, 3 * p1, 9 * p1, 27 * p1, 81 * p1]

private def reachMask : List ℕ → ℕ
  | [] => 1
  | w :: ws =>
    let m := reachMask ws
    m ||| (m <<< w)

private lemma reachMask_sound :
    ∀ {ws : List ℕ} {k : ℕ}, ws.Nodup → (reachMask ws).testBit k = true →
      ∃ s ⊆ ws.toFinset, ∑ y ∈ s, y = k
  | [], k, _, hk => by
    simp only [reachMask] at hk
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hk
    subst hk0
    exact ⟨∅, empty_subset _, by simp⟩
  | w :: ws, k, hnd, hk => by
    obtain ⟨hw_not, hnd_ws⟩ := List.nodup_cons.mp hnd
    simp only [reachMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with h1 | ⟨hle, h2⟩
    · obtain ⟨s, hs_sub, hs_sum⟩ := reachMask_sound hnd_ws h1
      exact ⟨s, hs_sub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hs_sum⟩
    · obtain ⟨s, hs_sub, hs_sum⟩ := reachMask_sound hnd_ws h2
      have hw_not_s : w ∉ s := fun h => hw_not (List.mem_toFinset.mp (hs_sub h))
      refine ⟨insert w s, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxs
        · simp
        · simp [List.mem_toFinset.mp (hs_sub hxs)]
      · rw [sum_insert hw_not_s, hs_sum]; omega

private def checkBase4One (p1 : ℕ) (miss : List ℕ) : Bool :=
  let m := reachMask (base4List p1)
  (List.range 2101).all (fun k =>
    if k < 87 then (k % 2 == 1) || miss.contains k || m.testBit k
    else m.testBit k)

private def checkBase4All : Bool :=
  checkBase4One 11 [2, 6, 26] &&
  checkBase4One 13 [2, 6, 18] &&
  checkBase4One 17 [2, 6, 14] &&
  checkBase4One 19 [2, 6, 14, 18, 42] &&
  checkBase4One 23 [2, 6, 14, 18] &&
  checkBase4One 29 [2, 6, 14, 18, 26] &&
  checkBase4One 31 [2, 6, 14, 18, 26, 54] &&
  checkBase4One 37 [2, 6, 14, 18, 26, 42] &&
  checkBase4One 41 [2, 6, 14, 18, 26, 86] &&
  checkBase4One 43 [2, 6, 14, 18, 26, 42] &&
  checkBase4One 47 [2, 6, 14, 18, 26, 42, 62]

private theorem checkBase4All_ok : checkBase4All = true := by decide +kernel

private lemma base4List_sub_baseSetP (p1 : ℕ) : (base4List p1).toFinset ⊆ baseSetP p1 4 := by
  intro x hx
  simp only [List.mem_toFinset, base4List, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [baseSetP, mem_union, mem_image, mem_range]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl ⟨0, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨1, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨2, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨3, by decide, by norm_num⟩)
  · exact Or.inl (Or.inl ⟨4, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨0, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨1, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨2, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨3, by decide, by norm_num⟩)
  · exact Or.inl (Or.inr ⟨4, by decide, by norm_num⟩)
  · exact Or.inr ⟨0, by decide, by ring⟩
  · exact Or.inr ⟨1, by decide, by ring⟩
  · exact Or.inr ⟨2, by decide, by ring⟩
  · exact Or.inr ⟨3, by decide, by ring⟩
  · exact Or.inr ⟨4, by decide, by ring⟩

private lemma reachP_of_checkBase4One {p1 : ℕ} {miss : List ℕ}
    (hnd : (base4List p1).Nodup) (hchk : checkBase4One p1 miss = true)
    {k : ℕ} (hk : k ≤ 2100) (hspec : k < 87 → k % 2 = 0 ∧ k ∉ miss) :
    ReachP p1 4 k := by
  have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega))
  have hbit : (reachMask (base4List p1)).testBit k = true := by
    by_cases hlt : k < 87
    · simp only [hlt, ite_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hall
      obtain ⟨hev, hnotm⟩ := hspec hlt
      rcases hall with (hodd | hmem) | hbit
      · omega
      · exact (hnotm hmem).elim
      · exact hbit
    · simpa [hlt] using hall
  obtain ⟨s, hs_sub, hs_sum⟩ := reachMask_sound hnd hbit
  exact ⟨s, hs_sub.trans (base4List_sub_baseSetP p1), hs_sum⟩

private lemma reachP_interval {p1 : ℕ}
    (hbase : ∀ k, 87 ≤ k → k ≤ 2100 → ReachP p1 4 k) :
    ∀ t, ∀ k, 87 ≤ k → k ≤ 2100 * 3 ^ t → ReachP p1 (4 + t) k
  | 0, k, hlo, hhi => hbase k hlo (by simpa using hhi)
  | t + 1, k, hlo, hhi => by
    by_cases hle : k ≤ 2100 * 3 ^ t
    · obtain ⟨s, hs_sub, hs_sum⟩ := reachP_interval hbase t k hlo hle
      exact ⟨s, hs_sub.trans (baseSetP_mono (by omega)), hs_sum⟩
    · have hge2100 : 2100 ≤ 2100 * 3 ^ t := Nat.le_mul_of_pos_right 2100 (pow_pos (by decide : 0 < 3) t)
      have hmul3 : 2100 * 3 ^ (t + 1) = 3 * (2100 * 3 ^ t) := by rw [pow_succ]; ring
      have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases hr : k % 3
      · have hrec := reachP_interval hbase t (k / 3) (by omega) (by omega)
        have heq : k = 3 * (k / 3) + 0 := by omega
        rw [heq]; exact reachP_step hrec (Or.inl rfl)
      · have hrec := reachP_interval hbase t (k / 3) (by omega) (by omega)
        have heq : k = 3 * (k / 3) + 1 := by omega
        rw [heq]; exact reachP_step hrec (Or.inr (Or.inl rfl))
      · have hrec := reachP_interval hbase t ((k - 8) / 3) (by omega) (by omega)
        have heq : k = 3 * ((k - 8) / 3) + 8 := by omega
        rw [heq]; exact reachP_step hrec (Or.inr (Or.inr rfl))

private def CoversInterval (A : Finset ℕ) (L R : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ R → ∃ s ⊆ A, ∑ y ∈ s, y = x

private lemma coversP_scale_base {p1 d : ℕ}
    (hbase : ∀ k, 87 ≤ k → k ≤ 2100 → ReachP p1 4 k) (hd : 0 < d) :
    ∀ v, 87 ≤ v → v ≤ 2100 * 3 ^ 10 →
      ∃ t ⊆ (baseSetP p1 14).image (fun x => d * x), ∑ y ∈ t, y = d * v := by
  intro v hlo hhi
  obtain ⟨s, hs_sub, hs_sum⟩ := reachP_interval hbase 10 v hlo hhi
  refine ⟨s.image (fun x => d * x), image_subset_image hs_sub, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h), ← Finset.mul_sum, hs_sum]

private lemma coversP_extend {A : Finset ℕ} {p1 m0 d : ℕ}
    (hbase : ∀ k, 87 ≤ k → k ≤ 2100 → ReachP p1 4 k) (hd : 0 < d)
    (hA : CoversInterval A 87 m0)
    (hdisj : Disjoint A ((baseSetP p1 14).image (fun x => d * x)))
    (hoverlap : 87 * d + 87 ≤ m0) :
    CoversInterval (A ∪ (baseSetP p1 14).image (fun x => d * x)) 87 (m0 + d * (2100 * 3 ^ 10)) := by
  set U := 2100 * 3 ^ 10
  have hU87 : 87 ≤ U := by norm_num [U]
  intro x hx_lo hx_hi
  by_cases h1 : x ≤ m0
  · obtain ⟨s, hs_sub, hs_sum⟩ := hA x hx_lo h1
    exact ⟨s, hs_sub.trans subset_union_left, hs_sum⟩
  · by_cases h2 : x ≤ d * U + 87
    · set z := (x - 87) / d
      set y := 87 + (x - 87) % d
      have hy_lo : 87 ≤ y := by omega
      have hy_hi : y ≤ m0 := by have := Nat.mod_lt (x - 87) hd; omega
      have hz_lo : 87 ≤ z := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      have hz_hi : z ≤ U := Nat.div_le_of_le_mul (by omega)
      have hyz : y + d * z = x := by dsimp [y, z]; have := Nat.div_add_mod (x - 87) d; omega
      obtain ⟨s, hs_sub, hs_sum⟩ := hA y hy_lo hy_hi
      obtain ⟨t, ht_sub, ht_sum⟩ := coversP_scale_base hbase hd z hz_lo hz_hi
      refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
      rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum, hyz]
    · set y := x - d * U
      obtain ⟨s, hs_sub, hs_sum⟩ := hA y (by omega) (by omega)
      obtain ⟨t, ht_sub, ht_sum⟩ := coversP_scale_base hbase hd U hU87 (le_refl U)
      refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
      rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]; omega

private def GoodDivP (p1 B D : ℕ) : Prop :=
  0 < D ∧ ¬ 3 ∣ D ∧ Even (D.factorization 7) ∧ Even (D.factorization p1) ∧
  ∀ p ∈ D.primeFactors, p ≠ 7 → p ≠ p1 → p ≤ B

set_option maxHeartbeats 400000 in
private lemma coversP_of_goodDiv {p1 B : ℕ}
    (hp1_pr : p1.Prime) (hp1_11 : 11 ≤ p1) (hp1_47 : p1 ≤ 47)
    (hB_lo : 2209 ≤ B) (hBU : 87 * B + 87 ≤ 2100 * 3 ^ 10)
    (hbase : ∀ k, 87 ≤ k → k ≤ 2100 → ReachP p1 4 k) :
    ∀ D, GoodDivP p1 B D →
      ∃ A : Finset ℕ, (∀ z ∈ A, z ∣ 3 ^ 14 * 7 * p1 * D) ∧
        CoversInterval A 87 (D * (2100 * 3 ^ 10)) := by
  set U := 2100 * 3 ^ 10
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro ⟨hD_pos, hD_not3, hD_ev7, hD_evp1, hD_pf⟩
    by_cases hD1 : D = 1
    · subst hD1
      refine ⟨baseSetP p1 14, ?_, ?_⟩
      · intro z hz; simpa using mem_baseSetP_dvd hz
      · intro x hx_lo hx_hi
        exact reachP_interval hbase 10 x hx_lo (by simpa only [one_mul] using hx_hi)
    · by_cases h7D : 7 ∣ D
      · have h7_pos : 0 < D.factorization 7 := (by decide : Nat.Prime 7).factorization_pos_of_dvd hD_pos.ne' h7D
        obtain ⟨t, ht⟩ := hD_ev7
        have h49D : 49 ∣ D := by
          have : 49 = 7 ^ 2 := by norm_num
          rw [this]; exact (Nat.pow_dvd_pow 7 (by omega)).trans (Nat.ordProj_dvd D 7)
        set D0 := D / 49
        have hD_eq : D = 49 * D0 := (Nat.mul_div_cancel' h49D).symm
        have hD0_pos : 0 < D0 := by omega
        have hD0_lt : D0 < D := by omega
        have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨49, by rw [mul_comm]; exact hD_eq⟩)
        have hD0_ev7 : Even (D0.factorization 7) := by
          have hfac : D.factorization 7 = 2 + D0.factorization 7 := by
            rw [hD_eq, Nat.factorization_mul (by decide) hD0_pos.ne', Finsupp.add_apply]
            have h49 : (49 : ℕ) = 7 ^ 2 := by norm_num
            rw [h49, Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_same]
          exact ⟨t - 1, by omega⟩
        have hD0_evp1 : Even (D0.factorization p1) := by
          have hfac : D.factorization p1 = D0.factorization p1 := by
            rw [hD_eq, Nat.factorization_mul (by decide) hD0_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => by
                have h7p : p1 ∣ 7 := hp1_pr.dvd_of_dvd_pow (show p1 ∣ 7 ^ 2 by simpa using h)
                have := (Nat.prime_dvd_prime_iff_eq hp1_pr (by decide : Nat.Prime 7)).mp h7p; omega),
              zero_add]
          rwa [← hfac]
        have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 7 → p ≠ p1 → p ≤ B := by
          intro p hp hp7 hpp1
          apply hD_pf p _ hp7 hpp1
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans ⟨49, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
        obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev7, hD0_evp1, hD0_pf⟩
        let S := (baseSetP p1 14).image (fun x => D * x)
        have hdisj : Disjoint A0 S := by
          rw [Finset.disjoint_left]
          intro z hzA hzS
          simp only [S, mem_image] at hzS; obtain ⟨x, _, rfl⟩ := hzS
          have h1 : D ∣ 3 ^ 14 * 7 * p1 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
          rw [hD_eq] at h1
          have h2 : 49 ∣ 3 ^ 14 * 7 * p1 := by
            have : D0 * 49 ∣ D0 * (3 ^ 14 * 7 * p1) := by
              have hl : D0 * 49 = 49 * D0 := by ring
              have hr : D0 * (3 ^ 14 * 7 * p1) = 3 ^ 14 * 7 * p1 * D0 := by ring
              rwa [hl, hr]
            exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
          have h3 : 7 ∣ 3 ^ 14 * p1 := by
            have : 7 * 7 ∣ 7 * (3 ^ 14 * p1) := by
              have hl : 7 * 7 = 49 := by norm_num
              have hr : 7 * (3 ^ 14 * p1) = 3 ^ 14 * 7 * p1 := by ring
              rw [hl, hr]; exact h2
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp this
          rcases (by decide : Nat.Prime 7).dvd_mul.mp h3 with h3a | h7p1
          · have := (by decide : Nat.Prime 7).dvd_of_dvd_pow h3a; omega
          · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp1_pr).mp h7p1; omega
        have hov : 87 * D + 87 ≤ D0 * U := by
          have h1 : 87 * 49 + 87 ≤ U := by dsimp [U]; norm_num
          have h2 : D0 * (87 * 49 + 87) ≤ D0 * U := Nat.mul_le_mul_left D0 h1
          have h3 : 87 * (49 * D0) + 87 ≤ D0 * (87 * 49 + 87) := by
            have heq : D0 * (87 * 49 + 87) = 87 * (49 * D0) + 87 * D0 := by ring
            have h87 : 87 ≤ 87 * D0 := Nat.le_mul_of_pos_right 87 hD0_pos
            linarith
          rw [hD_eq]; exact h3.trans h2
        have hcov := coversP_extend hbase hD_pos hA0_cov hdisj hov
        refine ⟨A0 ∪ S, ?_, ?_⟩
        · intro z hz
          rcases mem_union.mp hz with hzA | hzS
          · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨49, by rw [mul_comm]; exact hD_eq⟩)
          · simp only [S, mem_image] at hzS; obtain ⟨x, hx, rfl⟩ := hzS
            rw [mul_comm]; exact Nat.mul_dvd_mul_right (mem_baseSetP_dvd hx) D
        · intro x hx_lo hx_hi; exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))
      · by_cases hp1D : p1 ∣ D
        · have hp1_pos : 0 < D.factorization p1 := hp1_pr.factorization_pos_of_dvd hD_pos.ne' hp1D
          obtain ⟨t, ht⟩ := hD_evp1
          have hp1sqD : p1 ^ 2 ∣ D := (Nat.pow_dvd_pow p1 (by omega)).trans (Nat.ordProj_dvd D p1)
          set D0 := D / p1 ^ 2
          have hD_eq : D = p1 ^ 2 * D0 := (Nat.mul_div_cancel' hp1sqD).symm
          have hD0_pos : 0 < D0 := by
            by_contra h0; have : D0 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hD_eq; omega
          have hD0_lt : D0 < D := by
            rw [hD_eq]; exact lt_mul_of_one_lt_left hD0_pos (by nlinarith)
          have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨p1 ^ 2, by rw [mul_comm]; exact hD_eq⟩)
          have hD0_not7 : ¬ 7 ∣ D0 := fun h => h7D (h.trans ⟨p1 ^ 2, by rw [mul_comm]; exact hD_eq⟩)
          have hD0_ev7 : Even (D0.factorization 7) := by
            rw [Nat.factorization_eq_zero_of_not_dvd hD0_not7]; exact ⟨0, rfl⟩
          have hD0_evp1 : Even (D0.factorization p1) := by
            have hfac : D.factorization p1 = 2 + D0.factorization p1 := by
              rw [hD_eq, Nat.factorization_mul (pow_pos hp1_pr.pos 2).ne' hD0_pos.ne', Finsupp.add_apply,
                hp1_pr.factorization_pow, Finsupp.single_eq_same]
            exact ⟨t - 1, by omega⟩
          have hD0_pf : ∀ p ∈ D0.primeFactors, p ≠ 7 → p ≠ p1 → p ≤ B := by
            intro p hp hp7 hpp1
            apply hD_pf p _ hp7 hpp1
            rw [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, hp.2.1.trans ⟨p1 ^ 2, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
          obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev7, hD0_evp1, hD0_pf⟩
          let S := (baseSetP p1 14).image (fun x => D * x)
          have hdisj : Disjoint A0 S := by
            rw [Finset.disjoint_left]
            intro z hzA hzS
            simp only [S, mem_image] at hzS; obtain ⟨x, _, rfl⟩ := hzS
            have h1 : D ∣ 3 ^ 14 * 7 * p1 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
            rw [hD_eq] at h1
            have h2 : p1 ^ 2 ∣ 3 ^ 14 * 7 * p1 := by
              have : D0 * p1 ^ 2 ∣ D0 * (3 ^ 14 * 7 * p1) := by
                have hl : D0 * p1 ^ 2 = p1 ^ 2 * D0 := by ring
                have hr : D0 * (3 ^ 14 * 7 * p1) = 3 ^ 14 * 7 * p1 * D0 := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
            have h3 : p1 ∣ 3 ^ 14 * 7 := by
              have : p1 * p1 ∣ p1 * (3 ^ 14 * 7) := by
                have hl : p1 * p1 = p1 ^ 2 := (pow_two p1).symm
                have hr : p1 * (3 ^ 14 * 7) = 3 ^ 14 * 7 * p1 := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hp1_pr.pos).mp this
            rcases hp1_pr.dvd_mul.mp h3 with h3a | h7p
            · have := (Nat.prime_dvd_prime_iff_eq hp1_pr (by decide : Nat.Prime 3)).mp (hp1_pr.dvd_of_dvd_pow h3a); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp1_pr (by decide : Nat.Prime 7)).mp h7p; omega
          have hov : 87 * D + 87 ≤ D0 * U := by
            have hp1sq_le : p1 ^ 2 ≤ 47 ^ 2 := Nat.pow_le_pow_left hp1_47 2
            have h1 : 87 * p1 ^ 2 + 87 ≤ U := by
              have hle1 : 87 * p1 ^ 2 + 87 ≤ 87 * 47 ^ 2 + 87 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 87 hp1sq_le) 87
              have hle2 : 87 * 47 ^ 2 + 87 ≤ U := by dsimp [U]; norm_num
              exact hle1.trans hle2
            have h2 : D0 * (87 * p1 ^ 2 + 87) ≤ D0 * U := Nat.mul_le_mul_left D0 h1
            have h3 : 87 * (p1 ^ 2 * D0) + 87 ≤ D0 * (87 * p1 ^ 2 + 87) := by
              have heq : D0 * (87 * p1 ^ 2 + 87) = 87 * (p1 ^ 2 * D0) + 87 * D0 := by ring
              have h87 : 87 ≤ 87 * D0 := Nat.le_mul_of_pos_right 87 hD0_pos
              linarith
            rw [hD_eq]; exact h3.trans h2
          have hcov := coversP_extend hbase hD_pos hA0_cov hdisj hov
          refine ⟨A0 ∪ S, ?_, ?_⟩
          · intro z hz
            rcases mem_union.mp hz with hzA | hzS
            · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨p1 ^ 2, by rw [mul_comm]; exact hD_eq⟩)
            · simp only [S, mem_image] at hzS; obtain ⟨x, hx, rfl⟩ := hzS
              rw [mul_comm]; exact Nat.mul_dvd_mul_right (mem_baseSetP_dvd hx) D
          · intro x hx_lo hx_hi; exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))
        · obtain ⟨p, hp_pr, hpD⟩ := Nat.exists_prime_and_dvd hD1
          have hp_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpD, hD_pos.ne'⟩
          have hp7 : p ≠ 7 := fun h => h7D (h ▸ hpD)
          have hpp1 : p ≠ p1 := fun h => hp1D (h ▸ hpD)
          have hp3 : p ≠ 3 := fun h => hD_not3 (h ▸ hpD)
          have hp_le : p ≤ B := hD_pf p hp_mem hp7 hpp1
          set D0 := D / p
          have hD_eq : D = p * D0 := (Nat.mul_div_cancel' hpD).symm
          have hD0_pos : 0 < D0 := by
            by_contra h0; have : D0 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hD_eq; omega
          have hD0_lt : D0 < D := by rw [hD_eq]; exact lt_mul_of_one_lt_left hD0_pos hp_pr.one_lt
          have hD0_not3 : ¬ 3 ∣ D0 := fun h => hD_not3 (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
          have hD0_not7 : ¬ 7 ∣ D0 := fun h => h7D (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
          have hD0_notp1 : ¬ p1 ∣ D0 := fun h => hp1D (h.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩)
          have hD0_ev7 : Even (D0.factorization 7) := by
            rw [Nat.factorization_eq_zero_of_not_dvd hD0_not7]; exact ⟨0, rfl⟩
          have hD0_evp1 : Even (D0.factorization p1) := by
            rw [Nat.factorization_eq_zero_of_not_dvd hD0_notp1]; exact ⟨0, rfl⟩
          have hD0_pf : ∀ r ∈ D0.primeFactors, r ≠ 7 → r ≠ p1 → r ≤ B := by
            intro r hr hr7 hrp1
            apply hD_pf r _ hr7 hrp1
            rw [Nat.mem_primeFactors] at hr ⊢
            exact ⟨hr.1, hr.2.1.trans ⟨p, by rw [mul_comm]; exact hD_eq⟩, hD_pos.ne'⟩
          obtain ⟨A0, hA0_dvd, hA0_cov⟩ := ih D0 hD0_lt ⟨hD0_pos, hD0_not3, hD0_ev7, hD0_evp1, hD0_pf⟩
          let S := (baseSetP p1 14).image (fun x => D * x)
          have hdisj : Disjoint A0 S := by
            rw [Finset.disjoint_left]
            intro z hzA hzS
            simp only [S, mem_image] at hzS; obtain ⟨x, _, rfl⟩ := hzS
            have h1 : D ∣ 3 ^ 14 * 7 * p1 * D0 := (dvd_mul_right D x).trans (hA0_dvd _ hzA)
            rw [hD_eq] at h1
            have h2 : p ∣ 3 ^ 14 * 7 * p1 := by
              have : D0 * p ∣ D0 * (3 ^ 14 * 7 * p1) := by
                have hl : D0 * p = p * D0 := by ring
                have hr : D0 * (3 ^ 14 * 7 * p1) = 3 ^ 14 * 7 * p1 * D0 := by ring
                rwa [hl, hr]
              exact (Nat.mul_dvd_mul_iff_left hD0_pos).mp this
            rcases hp_pr.dvd_mul.mp h2 with h37 | hpp1'
            · rcases hp_pr.dvd_mul.mp h37 with h3a | h7p
              · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).mp (hp_pr.dvd_of_dvd_pow h3a))
              · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 7)).mp h7p)
            · exact hpp1 ((Nat.prime_dvd_prime_iff_eq hp_pr hp1_pr).mp hpp1')
          have hov : 87 * D + 87 ≤ D0 * U := by
            have h1 : 87 * p + 87 ≤ U := by omega
            have h2 : D0 * (87 * p + 87) ≤ D0 * U := Nat.mul_le_mul_left D0 h1
            have h3 : 87 * (p * D0) + 87 ≤ D0 * (87 * p + 87) := by
              have : D0 * (87 * p + 87) = 87 * (p * D0) + 87 * D0 := by ring
              omega
            rw [hD_eq]; exact h3.trans h2
          have hcov := coversP_extend hbase hD_pos hA0_cov hdisj hov
          refine ⟨A0 ∪ S, ?_, ?_⟩
          · intro z hz
            rcases mem_union.mp hz with hzA | hzS
            · exact (hA0_dvd z hzA).trans (Nat.mul_dvd_mul_left _ ⟨p, by rw [mul_comm]; exact hD_eq⟩)
            · simp only [S, mem_image] at hzS; obtain ⟨x, hx, rfl⟩ := hzS
              rw [mul_comm]; exact Nat.mul_dvd_mul_right (mem_baseSetP_dvd hx) D
          · intro x hx_lo hx_hi; exact hcov x hx_lo (le_trans hx_hi (Nat.le_add_left _ _))

/- ### Tight weighted AM-GM tail bound from `σ(n) ≤ 2 * n + 86` -/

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
        have hpe_eq : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
        calc p ^ e * p + p ^ e = (p ^ e + p ^ (e - 1)) * p := by rw [add_mul, hpe_eq]
          _ ≤ sigPow p e * p := Nat.mul_le_mul_right p hnat
      have hmulR : ((p ^ e : ℕ) : ℝ) * (p : ℝ) + ((p ^ e : ℕ) : ℝ) ≤ (sigPow p e : ℝ) * (p : ℝ) := by
        exact_mod_cast hmul
      rw [one_add_div hpR.ne', div_le_div_iff₀ hpR hpeR]
      linarith
    have hnonneg : 0 ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := by
      apply List.prod_nonneg
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; positivity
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

private lemma listProd_pos_of_pos :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → 0 < listProd xs
  | [], _ => by simp [listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, _⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp e) (listProd_pos_of_pos xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma list_prod_inv_eq :
    ∀ (xs : List (ℕ × ℕ)),
      (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod = 1 / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [list_prod_inv_eq xs]; ring

private lemma amgm_tail_bound_tight {curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (hprod_gt86 : 86 < listProd xs)
    (hsmall : SIG3 * (curSig * listSig xs) ≤ 2 * P3 * (curM * listProd xs) + 86)
    (hmax : curM * listProd xs ≤ MAX_M) :
    curM * (xs.length * (SIG3 * curSig)) ^ xs.length <
      (2 * P3 * curM - SIG3 * curSig + 1) ^ xs.length * MAX_M := by
  have hP_pos : 0 < listProd xs := listProd_pos_of_pos xs hpos
  set L := SIG3 * curSig
  set R := 2 * P3 * curM + 1
  have hL_pos : 0 < L := Nat.mul_pos (by norm_num [SIG3]) hcurSig
  set k := xs.length
  have hk_pos : 0 < k := List.length_pos_iff.mpr hne
  set d := 2 * P3 * curM - SIG3 * curSig + 1
  have hd_eq : R = L + d := by dsimp [R, L, d]; omega
  have hsum_lt : (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < (d : ℝ) / (L : ℝ) := by
    have h1 := one_add_sum_le_prod_one_add (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; positivity)
    rw [List.map_map] at h1
    have h2 := one_add_inv_prod_le_sig_div_prod xs hpos
    have h3 : (listSig xs : ℝ) / (listProd xs : ℝ) < (R : ℝ) / (L : ℝ) := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hP_pos) (Nat.cast_pos.mpr hL_pos)]
      have hnat : listSig xs * L < R * listProd xs := by
        have hl : listSig xs * L = SIG3 * (curSig * listSig xs) := by dsimp [L]; ring
        have hr : R * listProd xs = 2 * P3 * (curM * listProd xs) + listProd xs := by dsimp [R]; ring
        omega
      exact_mod_cast hnat
    have hR_eq : (R : ℝ) = (L : ℝ) + (d : ℝ) := by exact_mod_cast hd_eq
    have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
    have hRL : (R : ℝ) / (L : ℝ) = 1 + (d : ℝ) / (L : ℝ) := by rw [hR_eq, add_div, div_self hL_ne]
    have hchain : 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < 1 + (d : ℝ) / (L : ℝ) := by
      calc 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum
          ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := h1
        _ ≤ (listSig xs : ℝ) / (listProd xs : ℝ) := h2
        _ < (R : ℝ) / (L : ℝ) := h3
        _ = 1 + (d : ℝ) / (L : ℝ) := hRL
    linarith
  let f : Fin k → ℝ := fun i => (1 : ℝ) / ((xs.get i).1 : ℝ)
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ f i := fun i _ => by dsimp [f]; positivity
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ ((1 : ℝ) / (k : ℝ)) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), ((1 : ℝ) / (k : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr hk_pos).ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (k : ℝ)) f hw_nn hw_sum hf_nn
  have hsum_fin : ∑ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_get (by simp [k]) (fun i h1 h2 => by simp [f])
  have hprod_fin : ∏ i : Fin k, f i = (1 : ℝ) / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ) := by
    have h1 : ∏ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod := by
      rw [← List.prod_ofFn]; congr 1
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
        < (1 : ℝ) / (k : ℝ) * ((d : ℝ) / (L : ℝ)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (d : ℝ) / ((k : ℝ) * (L : ℝ)) := by ring
  have hlt_pow : ∏ i : Fin k, f i < ((d : ℝ) / ((k : ℝ) * (L : ℝ))) ^ k := by
    rw [← hgm_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hamgm ham_lt)
      (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf_nn i (Finset.mem_univ i)) _)) hk_pos.ne'
  rw [hprod_fin, div_pow] at hlt_pow
  have hprod_pos : 0 < (xs.map (fun x => x.1)).prod := by
    apply List.prod_pos
    intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact (hpos z hz).1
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

/- ### Three-mode certified kernel branch-and-bound checker for `excess ∈ {2, 6, 14, 18, 26, 42, 54, 62, 86}` -/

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

private def checkAmgmTight (rem curM curSig : ℕ) : Bool :=
  let B := SIG3 * curSig
  let rhs := 2 * P3 * curM
  if rhs <= B then true
  else
    let A1 := rhs - B + 1
    if curM * (rem * B) ^ rem < A1 ^ rem * MAX_M then false else true

private def checkExcOne (no3 no7 : Bool) (pMin curM num d exc : ℕ) : Bool :=
  if num <= exc then true
  else
    let rhs := num - exc
    if rhs % d != 0 then true
    else
      let p := rhs / d
      if p < pMin then true
      else if curM * p > MAX_M then true
      else if no3 && p % 6 != 1 then true
      else if no7 && p % 7 == 6 then true
      else !quickOk p

private def checkLeafPow (no3 no7 : Bool) (maxExc curM curSig p pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe > MAX_M then true
    else
      let ok :=
        if no3 && sp % 3 == 0 then true
        else if no7 && sp % 7 == 0 then true
        else
          let m := curM * pe
          let sm := curSig * sp
          if SIG3 * sm > 2 * P3 * m then
            if SIG3 * sm <= 2 * P3 * m + maxExc then false else true
          else true
      ok && checkLeafPow no3 no7 maxExc curM curSig p (pe * p) (sp + pe * p) fuel

private def checkLeafUniqueHigh (no3 no7 : Bool) (maxExc pMin curM curSig num d : ℕ) : Bool :=
  let p := num / d + 1
  if p < pMin then true
  else if curM * p * p > MAX_M then true
  else if !quickOk p then true
  else checkLeafPow no3 no7 maxExc curM curSig p (p * p) (1 + p + p * p) 10

private def checkRem2SF1 (curM curSig A6 B6 : ℕ) (checkHi : Bool) (p6 p6Hi d num : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * (p6 + 2) > MAX_M then true
    else
      let ok :=
        if quickOk p6 then
          checkExcOne true false (p6 + 2) (curM * p6) num d 2 &&
          checkExcOne true false (p6 + 2) (curM * p6) num d 14 &&
          checkExcOne true false (p6 + 2) (curM * p6) num d 26 &&
          checkExcOne true false (p6 + 2) (curM * p6) num d 62 &&
          checkExcOne true false (p6 + 2) (curM * p6) num d 86 &&
          (if !checkHi then true else checkLeafUniqueHigh true false 86 (p6 + 2) (curM * p6) (curSig * (p6 + 1)) num d)
        else true
      ok && checkRem2SF1 curM curSig A6 B6 checkHi (p6 + 6) p6Hi (d + A6) (num + B6) fuel

private def checkRem2SF2 (curM curSig A2 B2 : ℕ) (checkHi : Bool) (p6 p6Hi d num : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * (p6 + 2) > MAX_M then true
    else
      let ok :=
        if quickOk p6 && p6 % 7 != 6 then
          let ok6 :=
            if (num - 6) % d != 0 then true
            else
              let p7 := (num - 6) / d
              if p7 < p6 + 2 then true
              else if curM * p6 * p7 > MAX_M then true
              else if p7 % 7 == 6 then true
              else !quickOk p7
          if !ok6 then false
          else
            let ok18 :=
              if (num - 18) % d != 0 then true
              else
                let p7 := (num - 18) / d
                if p7 < p6 + 2 then true
                else if curM * p6 * p7 > MAX_M then true
                else if p7 % 7 == 6 then true
                else !quickOk p7
            if !ok18 then false
            else
              let ok54 :=
                if (num - 54) % d != 0 then true
                else
                  let p7 := (num - 54) / d
                  if p7 < p6 + 2 then true
                  else if curM * p6 * p7 > MAX_M then true
                  else if p7 % 7 == 6 then true
                  else !quickOk p7
              if !ok54 then false
              else if !checkHi then true
              else checkLeafUniqueHigh false true 54 (p6 + 2) (curM * p6) (curSig * (p6 + 1)) num d
        else true
      ok && checkRem2SF2 curM curSig A2 B2 checkHi (p6 + 2) p6Hi (d + A2) (num + B2) fuel

private def checkRem2SF3 (curM curSig A2 B2 : ℕ) (checkHi : Bool) (p6 p6Hi d num : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * (p6 + 2) > MAX_M then true
    else
      let ok :=
        if quickOk p6 then
          let ok42 :=
            if (num - 42) % d != 0 then true
            else
              let p7 := (num - 42) / d
              if p7 < p6 + 2 then true
              else if curM * p6 * p7 > MAX_M then true
              else !quickOk p7
          if !ok42 then false
          else if !checkHi then true
          else checkLeafUniqueHigh false false 42 (p6 + 2) (curM * p6) (curSig * (p6 + 1)) num d
        else true
      ok && checkRem2SF3 curM curSig A2 B2 checkHi (p6 + 2) p6Hi (d + A2) (num + B2) fuel

private def checkRem2HighPow (mode : ℕ) (curM curSig p6 pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * (p6 + 2) > MAX_M then true
    else
      let no3 := mode == 1
      let no7 := mode == 2
      let ok :=
        if no3 && sp % 3 == 0 then true
        else if no7 && sp % 7 == 0 then true
        else
          let nm := curM * pe
          let ns := curSig * sp
          let lhs := SIG3 * ns
          let rhs := 2 * P3 * nm
          if rhs <= lhs then true
          else
            let d := rhs - lhs
            if mode == 1 then
              checkExcOne true false (p6 + 2) nm lhs d 2 &&
              checkExcOne true false (p6 + 2) nm lhs d 14 &&
              checkExcOne true false (p6 + 2) nm lhs d 26 &&
              checkExcOne true false (p6 + 2) nm lhs d 62 &&
              checkExcOne true false (p6 + 2) nm lhs d 86 &&
              checkLeafUniqueHigh true false 86 (p6 + 2) nm ns lhs d
            else if mode == 2 then
              checkExcOne false true (p6 + 2) nm lhs d 6 &&
              checkExcOne false true (p6 + 2) nm lhs d 18 &&
              checkExcOne false true (p6 + 2) nm lhs d 54 &&
              checkLeafUniqueHigh false true 54 (p6 + 2) nm ns lhs d
            else
              checkExcOne false false (p6 + 2) nm lhs d 42 &&
              checkLeafUniqueHigh false false 42 (p6 + 2) nm ns lhs d
      ok && checkRem2HighPow mode curM curSig p6 (pe * p6) (sp + pe * p6) fuel

private def checkRem2High (mode : ℕ) (curM curSig p6 p6Hi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p6 > p6Hi then true
    else if curM * p6 * p6 * (p6 + 2) > MAX_M then true
    else
      let ok := if quickOk p6 then checkRem2HighPow mode curM curSig p6 (p6 * p6) (1 + p6 + p6 * p6) 8 else true
      ok && checkRem2High mode curM curSig (p6 + 2) p6Hi fuel

private def checkPow (no3 no7 : Bool) (rem p curM curSig pe sp : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * tailMinProd (p + 2) (rem - 1) > MAX_M then true
    else
      let ok :=
        if no3 && sp % 3 == 0 then true
        else if no7 && sp % 7 == 0 then true
        else
          let nm := curM * pe
          let ns := curSig * sp
          if SIG3 * ns < 2 * P3 * nm then f nm ns else true
      ok && checkPow no3 no7 rem p curM curSig (pe * p) (sp + pe * p) f fuel

private def checkLoop (no3 no7 : Bool) (rem p curM curSig lhs rhs : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * tailMinProd p rem > MAX_M then true
    else if lhs * tailUbNum p rem <= rhs * tailUbDen p rem then true
    else
      let ok := if quickOk p then checkPow no3 no7 rem p curM curSig p (1 + p) (f (p + 2)) 8 else true
      ok && checkLoop no3 no7 rem (p + 2) curM curSig lhs rhs f fuel

private def checkBox (mode maxGcd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => false
  | 2, pMin, curM, curSig =>
    if maxGcd % Nat.gcd curM curSig != 0 then true
    else
      let B := SIG3 * curSig
      let rhs := 2 * P3 * curM
      if rhs <= B then true
      else if checkAmgmTight 2 curM curSig then true
      else
        let A := rhs - B
        let pj := B / A + 1
        let pjOdd := if pj % 2 == 0 then pj + 1 else pj
        let pStart := max pMin pjOdd
        if curM * tailMinProd pStart 2 > MAX_M then true
        else if B * tailUbNum pStart 2 <= rhs * tailUbDen pStart 2 then true
        else
          let p6Hi := (2 * B) / A + 2
          let checkHi := !(curM * pStart * (pStart + 2) * (pStart + 2) > MAX_M)
          if mode == 1 then
            let p6Start := next1Mod6 pStart
            let checkHi1 := !(curM * p6Start * (p6Start + 2) * (p6Start + 2) > MAX_M)
            checkRem2SF1 curM curSig (6 * A) (6 * B) checkHi1 p6Start p6Hi (A * p6Start - B) (B * (p6Start + 1)) 100 &&
            checkRem2High 1 curM curSig pStart p6Hi 40
          else if mode == 2 then
            checkRem2SF2 curM curSig (2 * A) (2 * B) checkHi pStart p6Hi (A * pStart - B) (B * (pStart + 1)) 250 &&
            checkRem2High 2 curM curSig pStart p6Hi 40
          else
            checkRem2SF3 curM curSig (2 * A) (2 * B) checkHi pStart p6Hi (A * pStart - B) (B * (pStart + 1)) 250 &&
            checkRem2High 3 curM curSig pStart p6Hi 40
  | rem + 3, pMin, curM, curSig =>
    if maxGcd % Nat.gcd curM curSig != 0 then true
    else
      let B := SIG3 * curSig
      let rhs := 2 * P3 * curM
      if rhs <= B then true
      else if checkAmgmTight (rem + 3) curM curSig then true
      else
        let A := rhs - B
        let pj := B / A + 1
        let pjOdd := if pj % 2 == 0 then pj + 1 else pj
        let pStart := max pMin pjOdd
        if curM * tailMinProd pStart (rem + 3) > MAX_M then true
        else if B * tailUbNum pStart (rem + 3) <= rhs * tailUbDen pStart (rem + 3) then true
        else checkLoop (mode == 1) (mode == 2) (rem + 3) pStart curM curSig B rhs (fun np nm ns => checkBox mode maxGcd (rem + 2) np nm ns) 150

private def checkSeven (no3 : Bool) (f : ℕ → ℕ → Bool) (pe7 sp7 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if pe7 * tailMinProd 17 7 > MAX_M then true
    else
      let ok := if no3 && sp7 % 3 == 0 then true else f pe7 sp7
      ok && checkSeven no3 f (pe7 * 7) (sp7 + pe7 * 7) fuel

private def checkMode3P1 (f : ℕ → ℕ → ℕ → Bool) (pe7 sp7 : ℕ) : Bool :=
  [19, 37, 43, 47].all (fun p =>
    checkPow false false 7 p pe7 sp7 p (1 + p) (f (p + 2)) 8)

private theorem ok1 : checkSeven true (checkBox 1 (7 * 13 * 31 * 43) 7 17) 7 8 8 = true := by decide +kernel
private theorem ok2 : checkSeven false (checkBox 2 1 7 17) 7 8 8 = true := by decide +kernel
private theorem ok3 : checkSeven false (checkMode3P1 (checkBox 3 7 6)) 7 8 8 = true := by decide +kernel

private lemma tailValid_pos {no3 no7 : Bool} :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid no3 no7 b xs → ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2
  | _, [], _, _, hx => by simp at hx
  | _, (p, e) :: xs, ⟨_, hp, _, he, _, _, htail⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hp.pos, he⟩
    · exact tailValid_pos htail x hx'

private lemma listProd_pos {no3 no7 : Bool} :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid no3 no7 b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma tailValid_mono {no3 no7 : Bool} {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b)
    (hv : TailValid no3 no7 b xs) : TailValid no3 no7 a xs := by
  cases xs with
  | nil => trivial
  | cons x xs => obtain ⟨p, e⟩ := x; exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt {no3 no7 : Bool} :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid no3 no7 b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by simp [listProd]; exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1); omega
    · exact not_dvd_listProd_of_lt htail hp (by omega) h2

private lemma sigma_listProd_eq_listSig {no3 no7 : Bool} :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid no3 no7 b xs → sigma (listProd xs) = listSig xs
  | _, [], _ => by simp [sigma, listProd, listSig]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, _, htail⟩ => by
    simp only [listProd, listSig]
    have hndvd : ¬ p ∣ listProd xs := not_dvd_listProd_of_lt htail hp (by omega)
    have hcop : Nat.Coprime (p ^ e) (listProd xs) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq hp e, sigma_listProd_eq_listSig htail]

private lemma tailValid_append {no3 no7 : Bool} {b : ℕ} {xs ys : List (ℕ × ℕ)}
    (hv : TailValid no3 no7 b (xs ++ ys)) :
    TailValid no3 no7 b xs ∧ ∃ c, TailValid no3 no7 c ys := by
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
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listSig, ih, mul_assoc]

private lemma listProd_gt_one {no3 no7 : Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hv : TailValid no3 no7 b xs) (hne : xs ≠ []) : 1 < listProd xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, _, _, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private lemma listProd_gt86_of_len_ge2 {no3 no7 : Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hb : 17 ≤ b) (hlen : 2 ≤ xs.length) (hv : TailValid no3 no7 b xs) : 86 < listProd xs := by
  rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · obtain ⟨h1, _, _, he1, _, _, h2, _, _, he2, _, _, hrest⟩ := hv
    have hp1 : 17 ≤ p1 ^ e1 := (by omega : 17 ≤ p1).trans (Nat.le_self_pow he1.ne' p1)
    have hp2 : 17 ≤ p2 ^ e2 := (by omega : 17 ≤ p2).trans (Nat.le_self_pow he2.ne' p2)
    have hr : 1 ≤ listProd rest := listProd_pos hrest
    simp only [listProd]
    have h12 : 17 * 17 ≤ p1 ^ e1 * p2 ^ e2 := Nat.mul_le_mul hp1 hp2
    have h123 : 17 * 17 * 1 ≤ p1 ^ e1 * p2 ^ e2 * listProd rest := Nat.mul_le_mul h12 hr
    have : p1 ^ e1 * (p2 ^ e2 * listProd rest) = p1 ^ e1 * p2 ^ e2 * listProd rest := by ring
    omega

private lemma tailValid_of_sorted {no3 no7 : Bool} :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      (∀ x ∈ xs, nextP ≤ x.1) →
      (∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ (no3 = true → ¬ 3 ∣ sigPow x.1 x.2) ∧ (no7 = true → ¬ 7 ∣ sigPow x.1 x.2)) →
      xs.Pairwise (fun a b => a.1 < b.1) →
      TailValid no3 no7 nextP xs
  | _, [], _, _, _ => trivial
  | nextP, (p, e) :: xs, hge, hprop, hpw => by
    obtain ⟨hp, hodd, he, hns3, hns7⟩ := hprop (p, e) (List.mem_cons_self ..)
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    refine ⟨hge (p, e) (List.mem_cons_self ..), hp, hodd, he, hns3, hns7, ?_⟩
    apply tailValid_of_sorted
    · intro x hx
      have hlt : p < x.1 := hhead x hx
      have hxo : Odd x.1 := (hprop x (List.mem_cons_of_mem _ hx)).2.1
      obtain ⟨k1, hk1⟩ := hodd; obtain ⟨k2, hk2⟩ := hxo; omega
    · intro x hx; exact hprop x (List.mem_cons_of_mem _ hx)
    · exact htail_pw

private lemma quickOk_of_prime_ge17 {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    quickOk p = true := by
  unfold quickOk
  have hne : ∀ q, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hqp hmod
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hne 3 (by decide) (by omega), hne 5 (by decide) (by omega)⟩,
    hne 7 (by decide) (by omega)⟩, hne 11 (by decide) (by omega)⟩,
    hne 13 (by decide) (by omega)⟩

private lemma next1Mod6_spec {p q : ℕ} (hpq : p ≤ q) (hq6 : q % 6 = 1) :
    next1Mod6 p ≤ q ∧ next1Mod6 p % 6 = 1 := by
  dsimp only [next1Mod6]
  have hr : p % 6 < 6 := Nat.mod_lt p (by decide)
  split_ifs with h1
  · simp only [beq_iff_eq] at h1; exact ⟨hpq, h1⟩
  · simp only [beq_iff_eq] at h1; interval_cases h : p % 6 <;> omega

private lemma nextNo3_le_of_prime {nextP p : ℕ} (hodd : Odd nextP) (hge5 : 5 ≤ nextP)
    (hnp : nextP ≤ p) (hp : p.Prime) (hp_odd : Odd p) : nextNo3 nextP ≤ p := by
  unfold nextNo3
  split_ifs with h3
  · simp only [beq_iff_eq] at h3
    have hne : p ≠ nextP := by
      rintro rfl
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega
    obtain ⟨t1, ht1⟩ := hodd; obtain ⟨t2, ht2⟩ := hp_odd; omega
  · exact hnp

private lemma odd_nextNo3 {p : ℕ} (hodd : Odd p) : Odd (nextNo3 p) := by
  unfold nextNo3; split_ifs
  · obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by ring⟩
  · exact hodd

private lemma tailMinProd_le_listProd {no3 no7 : Bool} :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid no3 no7 nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _, _, _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hpe : nextNo3 nextP ≤ p ^ e := hc_le.trans (Nat.le_self_pow he.ne' p)
    have hc_odd : Odd (nextNo3 nextP + 2) := by obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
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

private lemma tailUb_sound {no3 no7 : Bool} :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid no3 no7 nextP xs →
      listSig xs * tailUbDen nextP xs.length ≤ listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _ => by simp [listSig, listProd, tailUbDen, tailUbNum]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) ≤ p ^ e * nextNo3 nextP :=
      (sigPow_mul_pred_lt hc2 hc_le).le
    have hc_odd : Odd (nextNo3 nextP + 2) := by obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hmul := Nat.mul_le_mul h1 h2
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ ≤ (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private lemma tailUb_strict {no3 no7 : Bool} :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid no3 no7 nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, _, _, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) < p ^ e * nextNo3 nextP :=
      sigPow_mul_pred_lt hc2 hc_le
    have hc_odd : Odd (nextNo3 nextP + 2) := by obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hpos : 0 < listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length := by
      apply Nat.mul_pos (listProd_pos htail)
      have : ∀ a k, 2 ≤ a → 0 < tailUbNum a k := by
        intro a k; induction k generalizing a with
        | zero => intro _; simp [tailUbNum]
        | succ k ih =>
          intro ha; simp only [tailUbNum]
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

private lemma checkAmgmTight_eq_false {rem curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hlen : xs.length = rem) (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (hprod_gt86 : 86 < listProd xs)
    (hsmall : SIG3 * (curSig * listSig xs) ≤ 2 * P3 * (curM * listProd xs) + 86)
    (hmax : curM * listProd xs ≤ MAX_M) :
    checkAmgmTight rem curM curSig = false := by
  have hamgm := amgm_tail_bound_tight hcurM hcurSig hne hpos hpref0 hprod_gt86 hsmall hmax
  rw [hlen] at hamgm
  unfold checkAmgmTight
  have h1 : ¬ (2 * P3 * curM ≤ SIG3 * curSig) := Nat.not_le_of_gt hpref0
  simp only [h1, ite_false, hamgm, ite_true]

private lemma prime_mod6_of_no3 {p : ℕ} (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p)
    (hns3 : ¬ 3 ∣ sigPow p 1) : p % 6 = 1 := by
  rw [sigPow_one] at hns3
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_pr).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h1p3 : (1 + p) % 3 ≠ 0 := fun h => hns3 (Nat.dvd_of_mod_eq_zero h)
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hp3_1 : p % 3 = 1 := by omega
  omega

private lemma prime_mod7_of_no7 {p : ℕ} (hns7 : ¬ 7 ∣ sigPow p 1) : p % 7 ≠ 6 := by
  rw [sigPow_one] at hns7
  intro h6; exact hns7 (Nat.dvd_of_mod_eq_zero (by omega))

private lemma checkExcOne_sound {no3 no7 : Bool} {pMin curM curSig d exc p : ℕ}
    (hchk : checkExcOne no3 no7 pMin curM (SIG3 * curSig) d exc = true)
    (hd : d = 2 * P3 * curM - SIG3 * curSig)
    (hpref : SIG3 * curSig < 2 * P3 * curM)
    (hp_ge : pMin ≤ p) (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p)
    (hns3 : no3 = true → ¬ 3 ∣ sigPow p 1) (hns7 : no7 = true → ¬ 7 ∣ sigPow p 1)
    (hmax : curM * p ≤ MAX_M)
    (hexc : SIG3 * (curSig * sigPow p 1) = 2 * P3 * (curM * p) + exc) : False := by
  have hd_pos : 0 < d := by omega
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
  have hdiv : (SIG3 * curSig - exc) / d = p := by rw [hrhs_eq, Nat.mul_div_cancel_left p hd_pos]
  have hqk : quickOk p = true := quickOk_of_prime_ge17 hp_pr hp17
  have hno3_f : (no3 && p % 6 != 1) = false := by
    cases no3
    · simp
    · have hp6 := prime_mod6_of_no3 hp_pr hp17 hp_odd (hns3 rfl)
      simp [hp6]
  have hno7_f : (no7 && p % 7 == 6) = false := by
    cases no7
    · simp
    · have hp7 := prime_mod7_of_no7 (hns7 rfl)
      simp [beq_false_of_ne hp7]
  unfold checkExcOne at hchk
  have h1 : ¬ (SIG3 * curSig ≤ exc) := by omega
  have h2 : ((SIG3 * curSig - exc) % d != 0) = false := by simp [hmod0]
  have h3 : ¬ (p < pMin) := by omega
  have h4 : ¬ (curM * p > MAX_M) := by omega
  simp only [h1, ite_false, h2, Bool.false_eq_true, hdiv, h3, h4, hno3_f, hno7_f, hqk, Bool.not_true] at hchk

private lemma checkLeafPow_sound {no3 no7 : Bool} {maxExc curM curSig p e : ℕ}
    (hp1 : 1 ≤ p)
    (hns3 : no3 = true → ¬ 3 ∣ sigPow p e) (hns7 : no7 = true → ¬ 7 ∣ sigPow p e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + maxExc) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkLeafPow no3 no7 maxExc curM curSig p (p ^ j) (sigPow p j) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkLeafPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkLeafPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hle : curM * p ^ j ≤ MAX_M := (Nat.mul_le_mul_left curM hpow_le).trans hmax
    have hnot : ¬ (curM * p ^ j > MAX_M) := by omega
    simp only [hnot, ite_false] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq
      have hno3_f : (no3 && sigPow p j % 3 == 0) = false := by
        cases no3
        · simp
        · simp [beq_false_of_ne (fun h0 => hns3 rfl (Nat.dvd_of_mod_eq_zero h0))]
      have hno7_f : (no7 && sigPow p j % 7 == 0) = false := by
        cases no7
        · simp
        · simp [beq_false_of_ne (fun h0 => hns7 rfl (Nat.dvd_of_mod_eq_zero h0))]
      simp only [hno3_f, hno7_f, Bool.false_eq_true, ite_false, hab, hsmall, ite_true] at hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkLeafPow_sound hp1 hns3 hns7 hmax hab hsmall fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLeafUniqueHigh_sound {no3 no7 : Bool} {maxExc pMin curM curSig d p e : ℕ}
    (hchk : checkLeafUniqueHigh no3 no7 maxExc pMin curM curSig (SIG3 * curSig) d = true)
    (hmaxE : maxExc ≤ 86)
    (hd : d = 2 * P3 * curM - SIG3 * curSig)
    (hpref : SIG3 * curSig < 2 * P3 * curM)
    (hcs_pos : 0 < curSig)
    (hp_ge : pMin ≤ p) (hp_pr : p.Prime) (hp17 : 17 ≤ p)
    (he2 : 2 ≤ e) (hns3 : no3 = true → ¬ 3 ∣ sigPow p e) (hns7 : no7 = true → ¬ 7 ∣ sigPow p e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hsmall : SIG3 * (curSig * sigPow p e) ≤ 2 * P3 * (curM * p ^ e) + maxExc) : False := by
  set num := SIG3 * curSig
  have hd_pos : 0 < d := by omega
  have hnum_gt : maxExc < num := by
    have h1 : SIG3 ≤ num := Nat.le_mul_of_pos_right SIG3 hcs_pos
    have h2 : 86 < SIG3 := by norm_num [SIG3]
    omega
  have he_eq : e = (e - 1) + 1 := by omega
  have hsig_split : sigPow p e = sigPow p (e - 1) + p ^ e := by
    conv_lhs => rw [he_eq]; rw [sigPow_succ, ← he_eq]
  have hd_add : d + num = 2 * P3 * curM := by omega
  have hmul_eq : num * sigPow p (e - 1) ≤ d * p ^ e + maxExc ∧ d * p ^ e < num * sigPow p (e - 1) := by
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
    have hpe : p ^ e = p * p ^ (e - 1) := by conv_lhs => rw [he_eq]; rw [pow_succ, mul_comm]
    rw [hpe] at h2
    have h4 : num < d * p := Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using h2)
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
    else checkLeafPow no3 no7 maxExc curM curSig (num / d + 1) ((num / d + 1) * (num / d + 1))
      (1 + (num / d + 1) + (num / d + 1) * (num / d + 1)) 10) = true at hchk
  rw [hp_eq] at hchk
  have h1 : ¬ (p < pMin) := by omega
  have h2 : ¬ (curM * p * p > MAX_M) := by omega
  simp only [h1, h2, hqk, Bool.not_true, Bool.false_eq_true, ite_false] at hchk
  have h2eq : p * p = p ^ 2 := (pow_two p).symm
  have hs2eq : 1 + p + p * p = sigPow p 2 := (sigPow_two p).symm
  rw [hs2eq, h2eq] at hchk
  exact checkLeafPow_sound hp_pr.pos hns3 hns7 hmax hab hsmall 10 2 (by decide) he2 hchk

private def ModeExc (mode exc : ℕ) : Prop :=
  if mode = 1 then exc = 2 ∨ exc = 14 ∨ exc = 26 ∨ exc = 62 ∨ exc = 86
  else if mode = 2 then exc = 6 ∨ exc = 18 ∨ exc = 54
  else exc = 42

private lemma checkRem2SF1_sound {curM curSig A B p6 p7 e7 exc : ℕ}
    (hA : A = 2 * P3 * curM - SIG3 * curSig) (hB : B = SIG3 * curSig)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM) (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6) (hp6_ns3 : ¬ 3 ∣ sigPow p6 1)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : ¬ 3 ∣ sigPow p7 e7)
    (hmax : curM * (p6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)))
    (hexc_eq : SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 * p7 ^ e7)) + exc)
    (hexc_m : exc = 2 ∨ exc = 14 ∨ exc = 26 ∨ exc = 62 ∨ exc = 86)
    (hpref6 : SIG3 * (curSig * sigPow p6 1) < 2 * P3 * (curM * p6))
    {p6Hi : ℕ} (hp6_hi : p6 ≤ p6Hi) :
    ∀ (checkHi : Bool),
      (checkHi = false → curM * p6 * (p6 + 2) * (p6 + 2) > MAX_M) →
      ∀ fuel q, q % 6 = 1 → q ≤ p6 → B < A * q →
        checkRem2SF1 curM curSig (6 * A) (6 * B) checkHi q p6Hi (A * q - B) (B * (q + 1)) fuel = true → False
  | _, _, 0, _, _, _, _, hchk => by simp [checkRem2SF1] at hchk
  | checkHi, hhi_spec, fuel + 1, q, hq6, hqp6, hq_gt, hchk => by
    unfold checkRem2SF1 at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hq_le_max : curM * q * (q + 2) ≤ MAX_M := by
      have h1 : q * (q + 2) ≤ p6 * p7 ^ e7 := Nat.mul_le_mul hqp6 ((by omega : q + 2 ≤ p7).trans (Nat.le_self_pow he7.ne' p7))
      have : curM * q * (q + 2) = curM * (q * (q + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM h1).trans hmax
    have hnot2 : ¬ (curM * q * (q + 2) > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p6
    · subst hqp_eq
      have hqk6 : quickOk q = true := quickOk_of_prime_ge17 hp6_pr hp6_17
      simp only [hqk6, ite_true, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨hc2, hc14⟩, hc26⟩, hc62⟩, hc86⟩, hcHi⟩
      set nm := curM * q
      set ns := curSig * (q + 1)
      have hnum_eq : B * (q + 1) = SIG3 * ns := by rw [hB]; dsimp [ns]; ring
      have hd_eq : A * q - B = 2 * P3 * nm - SIG3 * ns := by
        have hAB : A + B = 2 * P3 * curM := by omega
        have h1 : (A + B) * q = 2 * P3 * nm := by rw [hAB]; dsimp [nm]; ring
        have h2 : B * (q + 1) = B * q + B := by ring
        have h3 : A * q + B * q = (A + B) * q := by ring
        rw [← hnum_eq]; omega
      have hpref_nm : SIG3 * ns < 2 * P3 * nm := by
        rw [sigPow_one] at hpref6
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1] using hpref6
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by
        rw [sigPow_one] at hab
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + exc := by
        rw [sigPow_one] at hexc_eq
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hexc_eq
      rw [hnum_eq] at hc2 hc14 hc26 hc62 hc86 hcHi
      by_cases he7_1 : e7 = 1
      · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
        rcases hexc_m with rfl | rfl | rfl | rfl | rfl
        · exact checkExcOne_sound hc2 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hexc_nm
        · exact checkExcOne_sound hc14 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hexc_nm
        · exact checkExcOne_sound hc26 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hexc_nm
        · exact checkExcOne_sound hc62 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hexc_nm
        · exact checkExcOne_sound hc86 hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hexc_nm
      · have he7_2 : 2 ≤ e7 := by omega
        have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 86 := by
          rcases hexc_m with rfl | rfl | rfl | rfl | rfl <;> omega
        cases hch : checkHi
        · have hgt := hhi_spec hch
          have hle2 : curM * q * (q + 2) * (q + 2) ≤ MAX_M := by
            have h1 : (q + 2) * (q + 2) ≤ p7 ^ e7 :=
              calc (q + 2) * (q + 2) ≤ p7 * p7 := Nat.mul_le_mul hp7_ge hp7_ge
                _ = p7 ^ 2 := (pow_two p7).symm
                _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.pos he7_2
            calc curM * q * (q + 2) * (q + 2) = curM * (q * ((q + 2) * (q + 2))) := by ring
              _ ≤ curM * (q * p7 ^ e7) := Nat.mul_le_mul_left curM (Nat.mul_le_mul_left q h1)
              _ ≤ MAX_M := hmax
          dsimp [nm] at hgt; omega
        · rw [hch] at hcHi; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcHi
          exact checkLeafUniqueHigh_sound hcHi (by decide) hd_eq hpref_nm (Nat.mul_pos hcs_pos (by omega))
            hp7_ge hp7_pr (by omega) he7_2 (fun _ => hp7_ns3) (fun h => by simp at h) hmax_nm hab_nm hsmall
    · have hp6_m6 := prime_mod6_of_no3 hp6_pr hp6_17 hp6_odd hp6_ns3
      have hq6_le : q + 6 ≤ p6 := by omega
      have hd_next : A * q - B + 6 * A = A * (q + 6) - B := by
        have : A * (q + 6) = A * q + 6 * A := by ring
        omega
      have hnum_next : B * (q + 1) + 6 * B = B * (q + 6 + 1) := by ring
      rw [hd_next, hnum_next] at hrec
      have hq_next_gt : B < A * (q + 6) := by
        have : A * q ≤ A * (q + 6) := Nat.mul_le_mul_left A (by omega)
        omega
      exact checkRem2SF1_sound hA hB hpref0 hcs_pos hp6_pr hp6_17 hp6_odd hp6_ns3
        hp7_ge hp7_pr hp7_odd he7 hp7_ns3 hmax hab hexc_eq hexc_m hpref6 hp6_hi
        checkHi hhi_spec fuel (q + 6) (by omega) hq6_le hq_next_gt hrec

private lemma checkRem2SF2_sound {curM curSig A B p6 p7 e7 exc : ℕ}
    (hA : A = 2 * P3 * curM - SIG3 * curSig) (hB : B = SIG3 * curSig)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM) (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6) (hp6_ns7 : ¬ 7 ∣ sigPow p6 1)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns7 : ¬ 7 ∣ sigPow p7 e7)
    (hmax : curM * (p6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)))
    (hexc_eq : SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 * p7 ^ e7)) + exc)
    (hexc_m : exc = 6 ∨ exc = 18 ∨ exc = 54)
    (hpref6 : SIG3 * (curSig * sigPow p6 1) < 2 * P3 * (curM * p6))
    {p6Hi : ℕ} (hp6_hi : p6 ≤ p6Hi) :
    ∀ (checkHi : Bool),
      (checkHi = false → curM * p6 * (p6 + 2) * (p6 + 2) > MAX_M) →
      ∀ fuel q, Odd q → q ≤ p6 → B < A * q →
        checkRem2SF2 curM curSig (2 * A) (2 * B) checkHi q p6Hi (A * q - B) (B * (q + 1)) fuel = true → False
  | _, _, 0, _, _, _, _, hchk => by simp [checkRem2SF2] at hchk
  | checkHi, hhi_spec, fuel + 1, q, hq_odd, hqp6, hq_gt, hchk => by
    unfold checkRem2SF2 at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hq_le_max : curM * q * (q + 2) ≤ MAX_M := by
      have h1 : q * (q + 2) ≤ p6 * p7 ^ e7 := Nat.mul_le_mul hqp6 ((by omega : q + 2 ≤ p7).trans (Nat.le_self_pow he7.ne' p7))
      have : curM * q * (q + 2) = curM * (q * (q + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM h1).trans hmax
    have hnot2 : ¬ (curM * q * (q + 2) > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p6
    · subst hqp_eq
      have hqk6 : quickOk q = true := quickOk_of_prime_ge17 hp6_pr hp6_17
      have h7b : (q % 7 != 6) = true := bne_iff_ne.mpr (prime_mod7_of_no7 hp6_ns7)
      simp only [hqk6, h7b, and_self, ite_true] at hok
      set nm := curM * q
      set ns := curSig * (q + 1)
      have hnum_eq : B * (q + 1) = SIG3 * ns := by rw [hB]; dsimp [ns]; ring
      have hd_eq : A * q - B = 2 * P3 * nm - SIG3 * ns := by
        have hAB : A + B = 2 * P3 * curM := by omega
        have h1 : (A + B) * q = 2 * P3 * nm := by rw [hAB]; dsimp [nm]; ring
        have h2 : B * (q + 1) = B * q + B := by ring
        have h3 : A * q + B * q = (A + B) * q := by ring
        rw [← hnum_eq]; omega
      have hpref_nm : SIG3 * ns < 2 * P3 * nm := by
        rw [sigPow_one] at hpref6
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1] using hpref6
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by
        rw [sigPow_one] at hab
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + exc := by
        rw [sigPow_one] at hexc_eq
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hexc_eq
      set b6 : Bool :=
        if (B * (q + 1) - 6) % (A * q - B) != 0 then true
        else let p7c := (B * (q + 1) - 6) / (A * q - B)
          if p7c < q + 2 then true else if curM * q * p7c > MAX_M then true
          else if p7c % 7 == 6 then true else !quickOk p7c
      set b18 : Bool :=
        if (B * (q + 1) - 18) % (A * q - B) != 0 then true
        else let p7c := (B * (q + 1) - 18) / (A * q - B)
          if p7c < q + 2 then true else if curM * q * p7c > MAX_M then true
          else if p7c % 7 == 6 then true else !quickOk p7c
      set b54 : Bool :=
        if (B * (q + 1) - 54) % (A * q - B) != 0 then true
        else let p7c := (B * (q + 1) - 54) / (A * q - B)
          if p7c < q + 2 then true else if curM * q * p7c > MAX_M then true
          else if p7c % 7 == 6 then true else !quickOk p7c
      change (if (!b6) = true then false else if (!b18) = true then false else if (!b54) = true then false
        else if (!checkHi) = true then true
        else checkLeafUniqueHigh false true 54 (q + 2) nm ns (B * (q + 1)) (A * q - B)) = true at hok
      have hb6 : b6 = true := by
        cases hb : b6
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hb6] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      have hb18 : b18 = true := by
        cases hb : b18
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hb18] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      have hb54 : b54 = true := by
        cases hb : b54
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hb54] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      by_cases he7_1 : e7 = 1
      · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
        have hB_gt54 : 54 < B * (q + 1) := by
          have : SIG3 ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right SIG3 hcs_pos
          have : 54 < SIG3 := by norm_num [SIG3]
          nlinarith
        rcases hexc_m with rfl | rfl | rfl
        · have hc : checkExcOne false true (q + 2) nm (SIG3 * ns) (A * q - B) 6 = true := by
            unfold checkExcOne; rw [← hnum_eq]; have hn : ¬ (B * (q + 1) ≤ 6) := by omega
            dsimp [b6, nm] at hb6 ⊢; simpa [hn] using hb6
          exact checkExcOne_sound hc hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7) hmax_nm hexc_nm
        · have hc : checkExcOne false true (q + 2) nm (SIG3 * ns) (A * q - B) 18 = true := by
            unfold checkExcOne; rw [← hnum_eq]; have hn : ¬ (B * (q + 1) ≤ 18) := by omega
            dsimp [b18, nm] at hb18 ⊢; simpa [hn] using hb18
          exact checkExcOne_sound hc hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7) hmax_nm hexc_nm
        · have hc : checkExcOne false true (q + 2) nm (SIG3 * ns) (A * q - B) 54 = true := by
            unfold checkExcOne; rw [← hnum_eq]; have hn : ¬ (B * (q + 1) ≤ 54) := by omega
            dsimp [b54, nm] at hb54 ⊢; simpa [hn] using hb54
          exact checkExcOne_sound hc hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7) hmax_nm hexc_nm
      · have he7_2 : 2 ≤ e7 := by omega
        have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 54 := by
          rcases hexc_m with rfl | rfl | rfl <;> omega
        cases hch : checkHi
        · have hgt := hhi_spec hch
          have hle2 : curM * q * (q + 2) * (q + 2) ≤ MAX_M := by
            have h1 : (q + 2) * (q + 2) ≤ p7 ^ e7 :=
              calc (q + 2) * (q + 2) ≤ p7 * p7 := Nat.mul_le_mul hp7_ge hp7_ge
                _ = p7 ^ 2 := (pow_two p7).symm
                _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.pos he7_2
            calc curM * q * (q + 2) * (q + 2) = curM * (q * ((q + 2) * (q + 2))) := by ring
              _ ≤ curM * (q * p7 ^ e7) := Nat.mul_le_mul_left curM (Nat.mul_le_mul_left q h1)
              _ ≤ MAX_M := hmax
          dsimp [nm] at hgt; omega
        · rw [hch] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok; rw [hnum_eq] at hok
          exact checkLeafUniqueHigh_sound hok (by decide) hd_eq hpref_nm (Nat.mul_pos hcs_pos (by omega))
            hp7_ge hp7_pr (by omega) he7_2 (fun h => by simp at h) (fun _ => hp7_ns7) hmax_nm hab_nm hsmall
    · have hq2_le : q + 2 ≤ p6 := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp6_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      have hd_next : A * q - B + 2 * A = A * (q + 2) - B := by
        have : A * (q + 2) = A * q + 2 * A := by ring
        omega
      have hnum_next : B * (q + 1) + 2 * B = B * (q + 2 + 1) := by ring
      rw [hd_next, hnum_next] at hrec
      have hq_next_gt : B < A * (q + 2) := by
        have : A * q ≤ A * (q + 2) := Nat.mul_le_mul_left A (by omega)
        omega
      exact checkRem2SF2_sound hA hB hpref0 hcs_pos hp6_pr hp6_17 hp6_odd hp6_ns7
        hp7_ge hp7_pr hp7_odd he7 hp7_ns7 hmax hab hexc_eq hexc_m hpref6 hp6_hi
        checkHi hhi_spec fuel (q + 2) hq2_odd hq2_le hq_next_gt hrec

private lemma checkRem2SF3_sound {curM curSig A B p6 p7 e7 : ℕ}
    (hA : A = 2 * P3 * curM - SIG3 * curSig) (hB : B = SIG3 * curSig)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM) (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7)
    (hmax : curM * (p6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)))
    (hexc_eq : SIG3 * (curSig * (sigPow p6 1 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 * p7 ^ e7)) + 42)
    (hpref6 : SIG3 * (curSig * sigPow p6 1) < 2 * P3 * (curM * p6))
    {p6Hi : ℕ} (hp6_hi : p6 ≤ p6Hi) :
    ∀ (checkHi : Bool),
      (checkHi = false → curM * p6 * (p6 + 2) * (p6 + 2) > MAX_M) →
      ∀ fuel q, Odd q → q ≤ p6 → B < A * q →
        checkRem2SF3 curM curSig (2 * A) (2 * B) checkHi q p6Hi (A * q - B) (B * (q + 1)) fuel = true → False
  | _, _, 0, _, _, _, _, hchk => by simp [checkRem2SF3] at hchk
  | checkHi, hhi_spec, fuel + 1, q, hq_odd, hqp6, hq_gt, hchk => by
    unfold checkRem2SF3 at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hq_le_max : curM * q * (q + 2) ≤ MAX_M := by
      have h1 : q * (q + 2) ≤ p6 * p7 ^ e7 := Nat.mul_le_mul hqp6 ((by omega : q + 2 ≤ p7).trans (Nat.le_self_pow he7.ne' p7))
      have : curM * q * (q + 2) = curM * (q * (q + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM h1).trans hmax
    have hnot2 : ¬ (curM * q * (q + 2) > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p6
    · subst hqp_eq
      have hqk6 : quickOk q = true := quickOk_of_prime_ge17 hp6_pr hp6_17
      simp only [hqk6, ite_true] at hok
      set nm := curM * q
      set ns := curSig * (q + 1)
      have hnum_eq : B * (q + 1) = SIG3 * ns := by rw [hB]; dsimp [ns]; ring
      have hd_eq : A * q - B = 2 * P3 * nm - SIG3 * ns := by
        have hAB : A + B = 2 * P3 * curM := by omega
        have h1 : (A + B) * q = 2 * P3 * nm := by rw [hAB]; dsimp [nm]; ring
        have h2 : B * (q + 1) = B * q + B := by ring
        have h3 : A * q + B * q = (A + B) * q := by ring
        rw [← hnum_eq]; omega
      have hpref_nm : SIG3 * ns < 2 * P3 * nm := by
        rw [sigPow_one] at hpref6
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1] using hpref6
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by
        rw [sigPow_one] at hab
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + 42 := by
        rw [sigPow_one] at hexc_eq
        have hq1 : q + 1 = 1 + q := by ring
        simpa [nm, ns, hq1, mul_assoc] using hexc_eq
      set b42 : Bool :=
        if (B * (q + 1) - 42) % (A * q - B) != 0 then true
        else let p7c := (B * (q + 1) - 42) / (A * q - B)
          if p7c < q + 2 then true else if curM * q * p7c > MAX_M then true else !quickOk p7c
      change (if (!b42) = true then false else if (!checkHi) = true then true
        else checkLeafUniqueHigh false false 42 (q + 2) nm ns (B * (q + 1)) (A * q - B)) = true at hok
      have hb42 : b42 = true := by
        cases hb : b42
        · rw [hb] at hok; simp at hok
        · rfl
      rw [hb42] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
      by_cases he7_1 : e7 = 1
      · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
        have hB_gt42 : 42 < B * (q + 1) := by
          have : SIG3 ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right SIG3 hcs_pos
          have : 42 < SIG3 := by norm_num [SIG3]
          nlinarith
        have hc : checkExcOne false false (q + 2) nm (SIG3 * ns) (A * q - B) 42 = true := by
          unfold checkExcOne; rw [← hnum_eq]; have hn : ¬ (B * (q + 1) ≤ 42) := by omega
          dsimp [b42, nm] at hb42 ⊢; simpa [hn] using hb42
        exact checkExcOne_sound hc hd_eq hpref_nm hp7_ge hp7_pr (by omega) hp7_odd (fun h => by simp at h) (fun h => by simp at h) hmax_nm hexc_nm
      · have he7_2 : 2 ≤ e7 := by omega
        have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 42 := by omega
        cases hch : checkHi
        · have hgt := hhi_spec hch
          have hle2 : curM * q * (q + 2) * (q + 2) ≤ MAX_M := by
            have h1 : (q + 2) * (q + 2) ≤ p7 ^ e7 :=
              calc (q + 2) * (q + 2) ≤ p7 * p7 := Nat.mul_le_mul hp7_ge hp7_ge
                _ = p7 ^ 2 := (pow_two p7).symm
                _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.pos he7_2
            calc curM * q * (q + 2) * (q + 2) = curM * (q * ((q + 2) * (q + 2))) := by ring
              _ ≤ curM * (q * p7 ^ e7) := Nat.mul_le_mul_left curM (Nat.mul_le_mul_left q h1)
              _ ≤ MAX_M := hmax
          dsimp [nm] at hgt; omega
        · rw [hch] at hok; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok; rw [hnum_eq] at hok
          exact checkLeafUniqueHigh_sound hok (by decide) hd_eq hpref_nm (Nat.mul_pos hcs_pos (by omega))
            hp7_ge hp7_pr (by omega) he7_2 (fun h => by simp at h) (fun h => by simp at h) hmax_nm hab_nm hsmall
    · have hq2_le : q + 2 ≤ p6 := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp6_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      have hd_next : A * q - B + 2 * A = A * (q + 2) - B := by
        have : A * (q + 2) = A * q + 2 * A := by ring
        omega
      have hnum_next : B * (q + 1) + 2 * B = B * (q + 2 + 1) := by ring
      rw [hd_next, hnum_next] at hrec
      have hq_next_gt : B < A * (q + 2) := by
        have : A * q ≤ A * (q + 2) := Nat.mul_le_mul_left A (by omega)
        omega
      exact checkRem2SF3_sound hA hB hpref0 hcs_pos hp6_pr hp6_17 hp6_odd
        hp7_ge hp7_pr hp7_odd he7 hmax hab hexc_eq hpref6 hp6_hi
        checkHi hhi_spec fuel (q + 2) hq2_odd hq2_le hq_next_gt hrec

private lemma checkRem2HighPow_sound {mode curM curSig p6 e6 p7 e7 exc : ℕ}
    (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3)
    (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_ns3 : (mode == 1) = true → ¬ 3 ∣ sigPow p6 e6) (hp6_ns7 : (mode == 2) = true → ¬ 7 ∣ sigPow p6 e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_17 : 17 ≤ p7) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : (mode == 1) = true → ¬ 3 ∣ sigPow p7 e7) (hp7_ns7 : (mode == 2) = true → ¬ 7 ∣ sigPow p7 e7)
    (hmax : curM * (p6 ^ e6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)))
    (hexc_eq : SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + exc)
    (hexc_m : ModeExc mode exc)
    (hpref6 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6)) :
    ∀ fuel j, 2 ≤ j → j ≤ e6 →
      checkRem2HighPow mode curM curSig p6 (p6 ^ j) (sigPow p6 j) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkRem2HighPow] at hchk
  | fuel + 1, j, hj2, hje, hchk => by
    unfold checkRem2HighPow at hchk
    have hpow_le : p6 ^ j ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6_pr.pos hje
    have hp7_le : p6 + 2 ≤ p7 ^ e7 := hp7_ge.trans (Nat.le_self_pow he7.ne' p7)
    have hle : curM * p6 ^ j * (p6 + 2) ≤ MAX_M := by
      have : curM * p6 ^ j * (p6 + 2) = curM * (p6 ^ j * (p6 + 2)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left curM (Nat.mul_le_mul hpow_le hp7_le)).trans hmax
    have hnot : ¬ (curM * p6 ^ j * (p6 + 2) > MAX_M) := by omega
    simp only [hnot, ite_false] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e6
    · subst hjeq
      have hno3_f : ((mode == 1) && sigPow p6 j % 3 == 0) = false := by
        rcases hmode with rfl | rfl | rfl
        · simp [beq_false_of_ne (fun h0 => hp6_ns3 rfl (Nat.dvd_of_mod_eq_zero h0))]
        · simp
        · simp
      have hno7_f : ((mode == 2) && sigPow p6 j % 7 == 0) = false := by
        rcases hmode with rfl | rfl | rfl
        · simp
        · simp [beq_false_of_ne (fun h0 => hp6_ns7 rfl (Nat.dvd_of_mod_eq_zero h0))]
        · simp
      have hnot_rhs : ¬ (2 * P3 * (curM * p6 ^ j) ≤ SIG3 * (curSig * sigPow p6 j)) := by omega
      simp only [hno3_f, hno7_f, Bool.false_eq_true, ite_false, hnot_rhs] at hok
      set nm := curM * p6 ^ j
      set ns := curSig * sigPow p6 j
      have hmax_nm : nm * p7 ^ e7 ≤ MAX_M := by simpa [nm, mul_assoc] using hmax
      have hab_nm : 2 * P3 * (nm * p7 ^ e7) < SIG3 * (ns * sigPow p7 e7) := by simpa [nm, ns, mul_assoc] using hab
      have hexc_nm : SIG3 * (ns * sigPow p7 e7) = 2 * P3 * (nm * p7 ^ e7) + exc := by simpa [nm, ns, mul_assoc] using hexc_eq
      have hns_pos : 0 < ns := by
        have : 0 < sigPow p6 j := by
          have h1 := sigPow_ge_two_terms (p := p6) (e := j) (by omega)
          have h2 := pow_pos hp6_pr.pos j; omega
        exact Nat.mul_pos hcs_pos this
      rcases hmode with rfl | rfl | rfl
      · simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨⟨⟨hc2, hc14⟩, hc26⟩, hc62⟩, hc86⟩, hcHi⟩
        simp only [ModeExc, ite_true] at hexc_m
        by_cases he7_1 : e7 = 1
        · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
          rcases hexc_m with rfl | rfl | rfl | rfl | rfl
          · exact checkExcOne_sound hc2 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hexc_nm
          · exact checkExcOne_sound hc14 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hexc_nm
          · exact checkExcOne_sound hc26 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hexc_nm
          · exact checkExcOne_sound hc62 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hexc_nm
          · exact checkExcOne_sound hc86 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hexc_nm
        · have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 86 := by
            rcases hexc_m with rfl | rfl | rfl | rfl | rfl <;> omega
          exact checkLeafUniqueHigh_sound hcHi (by decide) rfl hpref6 hns_pos hp7_ge hp7_pr hp7_17
            (by omega) (fun _ => hp7_ns3 rfl) (fun h => by simp at h) hmax_nm hab_nm hsmall
      · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨hc6, hc18⟩, hc54⟩, hcHi⟩
        simp only [ModeExc, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hexc_m
        by_cases he7_1 : e7 = 1
        · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
          rcases hexc_m with rfl | rfl | rfl
          · exact checkExcOne_sound hc6 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7 rfl) hmax_nm hexc_nm
          · exact checkExcOne_sound hc18 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7 rfl) hmax_nm hexc_nm
          · exact checkExcOne_sound hc54 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun h => by simp at h) (fun _ => hp7_ns7 rfl) hmax_nm hexc_nm
        · have hsmall : SIG3 * (ns * sigPow p7 e7) ≤ 2 * P3 * (nm * p7 ^ e7) + 54 := by
            rcases hexc_m with rfl | rfl | rfl <;> omega
          exact checkLeafUniqueHigh_sound hcHi (by decide) rfl hpref6 hns_pos hp7_ge hp7_pr hp7_17
            (by omega) (fun h => by simp at h) (fun _ => hp7_ns7 rfl) hmax_nm hab_nm hsmall
      · simp only [show (3 == 1) = false by decide, show (3 == 2) = false by decide, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok
        rcases hok with ⟨hc42, hcHi⟩
        simp only [ModeExc, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hexc_m
        subst hexc_m
        by_cases he7_1 : e7 = 1
        · subst he7_1; rw [pow_one] at hmax_nm hab_nm hexc_nm
          exact checkExcOne_sound hc42 rfl hpref6 hp7_ge hp7_pr hp7_17 hp7_odd (fun h => by simp at h) (fun h => by simp at h) hmax_nm hexc_nm
        · exact checkLeafUniqueHigh_sound hcHi (by decide) rfl hpref6 hns_pos hp7_ge hp7_pr hp7_17
            (by omega) (fun h => by simp at h) (fun h => by simp at h) hmax_nm hab_nm (by omega)
    · have hnext_pe : p6 ^ j * p6 = p6 ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p6 j + p6 ^ j * p6 = sigPow p6 (j + 1) := by rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkRem2HighPow_sound hmode hcs_pos hp6_pr hp6_ns3 hp6_ns7 hp7_ge hp7_pr hp7_17 hp7_odd
        he7 hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref6 fuel (j + 1) (by omega) (by omega) hrec

private lemma checkRem2High_sound {mode curM curSig p6 e6 p7 e7 p6Hi exc : ℕ}
    (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3) (hcs_pos : 0 < curSig)
    (hp6_pr : p6.Prime) (hp6_17 : 17 ≤ p6) (hp6_odd : Odd p6) (he6_2 : 2 ≤ e6)
    (hp6_ns3 : (mode == 1) = true → ¬ 3 ∣ sigPow p6 e6) (hp6_ns7 : (mode == 2) = true → ¬ 7 ∣ sigPow p6 e6) (hp6_hi : p6 ≤ p6Hi)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_17 : 17 ≤ p7) (hp7_odd : Odd p7)
    (he7 : 0 < e7) (hp7_ns3 : (mode == 1) = true → ¬ 3 ∣ sigPow p7 e7) (hp7_ns7 : (mode == 2) = true → ¬ 7 ∣ sigPow p7 e7)
    (hmax : curM * (p6 ^ e6 * p7 ^ e7) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)))
    (hexc_eq : SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) + exc)
    (hexc_m : ModeExc mode exc)
    (hpref6 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6)) :
    ∀ fuel q, Odd q → q ≤ p6 → checkRem2High mode curM curSig q p6Hi fuel = true → False
  | 0, _, _, _, hchk => by simp [checkRem2High] at hchk
  | fuel + 1, q, hq_odd, hqp6, hchk => by
    unfold checkRem2High at hchk
    have hnot1 : ¬ (q > p6Hi) := by omega
    have hle : curM * q * q * (q + 2) ≤ MAX_M := by
      have hq2 : q * q ≤ p6 ^ e6 :=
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
      exact checkRem2HighPow_sound hmode hcs_pos hp6_pr hp6_ns3 hp6_ns7 hp7_ge hp7_pr hp7_17 hp7_odd
        he7 hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref6 8 2 (by decide) he6_2 hok
    · have hq2_le : q + 2 ≤ p6 := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp6_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkRem2High_sound hmode hcs_pos hp6_pr hp6_17 hp6_odd he6_2 hp6_ns3 hp6_ns7 hp6_hi
        hp7_ge hp7_pr hp7_17 hp7_odd he7 hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref6
        fuel (q + 2) hq2_odd hq2_le hrec

private lemma checkPow_sound {no3 no7 : Bool} {rem p curM curSig e : ℕ} {f : ℕ → ℕ → Bool}
    {xs : List (ℕ × ℕ)}
    (hp1 : 1 ≤ p) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (hlen : xs.length = rem - 1) (htv : TailValid no3 no7 (p + 2) xs)
    (hns3 : no3 = true → ¬ 3 ∣ sigPow p e) (hns7 : no7 = true → ¬ 7 ∣ sigPow p e)
    (hmax : curM * p ^ e * listProd xs ≤ MAX_M)
    (hpref : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e))
    (hf : f (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkPow no3 no7 rem p curM curSig (p ^ j) (sigPow p j) f fuel = true → False
  | 0, _, _, _, hchk => by simp [checkPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hmin : tailMinProd (p + 2) (rem - 1) ≤ listProd xs := by
      rw [← hlen]
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      exact tailMinProd_le_listProd hodd2 (by omega) htv
    have hle : curM * p ^ j * tailMinProd (p + 2) (rem - 1) ≤ MAX_M :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left curM hpow_le) hmin).trans hmax
    have hnot : ¬ (curM * p ^ j * tailMinProd (p + 2) (rem - 1) > MAX_M) := by omega
    simp only [hnot, ite_false] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq
      have hno3_f : (no3 && sigPow p j % 3 == 0) = false := by
        cases no3
        · simp
        · simp [beq_false_of_ne (fun h0 => hns3 rfl (Nat.dvd_of_mod_eq_zero h0))]
      have hno7_f : (no7 && sigPow p j % 7 == 0) = false := by
        cases no7
        · simp
        · simp [beq_false_of_ne (fun h0 => hns7 rfl (Nat.dvd_of_mod_eq_zero h0))]
      simp only [hno3_f, hno7_f, Bool.false_eq_true, ite_false, hpref, ite_true] at hok
      exact hf hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkPow_sound hp1 hp_odd hp5 hlen htv hns3 hns7 hmax hpref hf fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLoop_sound {no3 no7 : Bool} {rem curM curSig p e : ℕ} {xs : List (ℕ × ℕ)}
    {f : ℕ → ℕ → ℕ → Bool}
    (hrem : 2 ≤ rem) (hlen : xs.length = rem - 1)
    (hp_pr : p.Prime) (hp17 : 17 ≤ p) (hp_odd : Odd p) (he : 0 < e)
    (hns3 : no3 = true → ¬ 3 ∣ sigPow p e) (hns7 : no7 = true → ¬ 7 ∣ sigPow p e)
    (htv : TailValid no3 no7 (p + 2) xs)
    (hmax : curM * (p ^ e * listProd xs) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p ^ e * listProd xs)) < SIG3 * (curSig * (sigPow p e * listSig xs)))
    (hpref : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e))
    (hf : f (p + 2) (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel q, Odd q → 5 ≤ q → q ≤ p →
      checkLoop no3 no7 rem q curM curSig (SIG3 * curSig) (2 * P3 * curM) f fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLoop] at hchk
  | fuel + 1, q, hq_odd, hq5, hqp, hchk => by
    unfold checkLoop at hchk
    have htv_q : TailValid no3 no7 q ((p, e) :: xs) := ⟨hqp, hp_pr, hp_odd, he, hns3, hns7, htv⟩
    have hlen_full : ((p, e) :: xs).length = rem := by simp [hlen]; omega
    have hmin_le : tailMinProd q rem ≤ p ^ e * listProd xs := by
      rw [← hlen_full]; exact tailMinProd_le_listProd hq_odd hq5 htv_q
    have hle : curM * tailMinProd q rem ≤ MAX_M := (Nat.mul_le_mul_left curM hmin_le).trans hmax
    have hnot1 : ¬ (curM * tailMinProd q rem > MAX_M) := by omega
    have hub : (sigPow p e * listSig xs) * tailUbDen q rem <
        (p ^ e * listProd xs) * tailUbNum q rem := by
      rw [← hlen_full]; exact tailUb_strict hq_odd hq5 htv_q (by simp)
    have hub_gt : (2 * P3 * curM) * tailUbDen q rem < (SIG3 * curSig) * tailUbNum q rem := by
      have hden_pos : 0 < tailUbDen q rem := tailUbDen_pos q rem (by omega)
      have h1 : (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem <
          (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := by
        have : 2 * P3 * (curM * (p ^ e * listProd xs)) = (2 * P3 * curM) * (p ^ e * listProd xs) := by ring
        have : SIG3 * (curSig * (sigPow p e * listSig xs)) = (SIG3 * curSig) * (sigPow p e * listSig xs) := by ring
        nlinarith
      have h2 : (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) ≤
          (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := Nat.mul_le_mul_left _ hub.le
      have h3 : (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem) <
          (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by
        calc (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem)
            = (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem := by ring
          _ < (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := h1
          _ = (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) := by ring
          _ ≤ (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := h2
          _ = (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum q rem ≤ (2 * P3 * curM) * tailUbDen q rem) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge17 hp_pr hp17
      simp only [hqk, ite_true] at hok
      have hchk_pow : checkPow no3 no7 rem q curM curSig (q ^ 1) (sigPow q 1) (f (q + 2)) 8 = true := by
        simpa [pow_one, sigPow_one] using hok
      have hmax' : curM * q ^ e * listProd xs ≤ MAX_M := by rwa [mul_assoc]
      exact checkPow_sound hp_pr.pos hp_odd (by omega) hlen htv hns3 hns7 hmax' hpref hf 8 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLoop_sound hrem hlen hp_pr hp17 hp_odd he hns3 hns7 htv hmax hab hpref hf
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
    have heq : e = (e - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [pow_succ, mul_comm]
  rw [hpe] at h2
  have h4 : B < A * p := Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using h2)
  have h5 : B / A + 1 ≤ p := by have := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by rw [mul_comm]; exact h4); omega
  change (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1)) ≤ p ∧
    Odd (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1))
  split_ifs with hev
  · simp only [beq_iff_eq] at hev; obtain ⟨t, ht⟩ := hp_odd; exact ⟨by omega, ⟨(B / A + 1) / 2, by omega⟩⟩
  · simp only [beq_iff_eq] at hev; exact ⟨h5, ⟨(B / A + 1) / 2, by omega⟩⟩

private lemma p6_le_p6Hi {curM curSig p6 e6 p7 e7 : ℕ}
    (hp6_17 : 17 ≤ p6) (hp7_ge : p6 + 2 ≤ p7)
    (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (_hpref1 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6))
    (_he6 : 0 < e6)
    (hab : 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) < SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7))) :
    p6 ≤ (2 * (SIG3 * curSig)) / (2 * P3 * curM - SIG3 * curSig) + 2 := by
  set B := SIG3 * curSig
  set A := 2 * P3 * curM - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = 2 * P3 * curM := by omega
  have hu6 : sigPow p6 e6 * (p6 - 1) < p6 ^ e6 * p6 := sigPow_mul_pred_lt (by omega) (le_refl p6)
  have hu7 : sigPow p7 e7 * (p6 + 1) < p7 ^ e7 * (p6 + 2) := by
    simpa using sigPow_mul_pred_lt (p := p7) (q := p6 + 2) (e := e7) (by omega) hp7_ge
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
      have hl : (A + B) * (p6 ^ e6 * p7 ^ e7) = 2 * P3 * (curM * (p6 ^ e6 * p7 ^ e7)) := by rw [hAB]; ring
      have hr : B * (sigPow p6 e6 * sigPow p7 e7) = SIG3 * (curSig * (sigPow p6 e6 * sigPow p7 e7)) := by dsimp [B]; ring
      rw [hl, hr]; exact Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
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
  have hA_p2 : 2 * B < A * (p6 - 2) := by
    have : (2 * B) / A < p6 - 2 := by omega
    have := (Nat.div_lt_iff_lt_mul hA_pos).mp this; linarith
  have hsq : (p6 - 1) * (p6 + 1) + 1 = p6 * p6 := by
    have : (p6 - 1 + 1) * (p6 - 1 + 1) = p6 * p6 := by rw [Nat.sub_add_cancel (by omega)]
    have hsub : p6 + 1 = (p6 - 1) + 2 := by omega
    rw [hsub]; nlinarith
  have hAp2 : A * (p6 - 2) + 2 * A = A * p6 := by
    have : A * ((p6 - 2) + 2) = A * p6 := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  nlinarith

private lemma checkBox_sound {mode maxGcd exc : ℕ} (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3)
    (hexc_m : ModeExc mode exc) :
    ∀ rem pMin curM curSig (xs : List (ℕ × ℕ)),
      checkBox mode maxGcd rem pMin curM curSig = true →
      0 < curM → 0 < curSig → Odd pMin → 17 ≤ pMin → xs.length = rem →
      TailValid (mode == 1) (mode == 2) pMin xs →
      curM * listProd xs ≤ MAX_M →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      SIG3 * (curSig * listSig xs) = 2 * P3 * (curM * listProd xs) + exc →
      (∀ d1 d2, d1 ∣ curM * listProd xs → d2 ∣ curSig * listSig xs → Nat.gcd d1 d2 ∣ maxGcd) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False
  | 0, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 1, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 2, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h17, hlen, htv, hmax, hab, hexc_eq, hgcd, hpref_all => by
    have hsmall86 : SIG3 * (curSig * listSig xs) ≤ 2 * P3 * (curM * listProd xs) + 86 := by
      rcases hmode with rfl | rfl | rfl
      · simp only [ModeExc, ite_true] at hexc_m; rcases hexc_m with rfl | rfl | rfl | rfl | rfl <;> omega
      · simp only [ModeExc, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hexc_m; rcases hexc_m with rfl | rfl | rfl <;> omega
      · simp only [ModeExc, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hexc_m; omega
    have hprod86 : 86 < listProd xs := listProd_gt86_of_len_ge2 h17 (by omega) htv
    rcases xs with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] [(p6, e6), (p7, e7)] rfl (by simp)
        simpa [listProd, listSig] using h
      have hpref1 : SIG3 * (curSig * sigPow p6 e6) < 2 * P3 * (curM * p6 ^ e6) := by
        have h := hpref_all [(p6, e6)] [(p7, e7)] rfl (by simp)
        simpa [listProd, listSig] using h
      have hamgm_f : checkAmgmTight 2 curM curSig = false :=
        checkAmgmTight_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hpref0 hprod86 hsmall86 hmax
      have hgcd_f : (maxGcd % Nat.gcd curM curSig != 0) = false := by
        have hdvd := hgcd curM curSig (dvd_mul_right ..) (dvd_mul_right ..)
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      obtain ⟨hp6_ge, hp6_pr, hp6_odd, he6_pos, hp6_ns3, hp6_ns7,
        hp7_ge, hp7_pr, hp7_odd, he7_pos, hp7_ns3, hp7_ns7, _⟩ := htv
      set B := SIG3 * curSig
      set rhs := 2 * P3 * curM
      set A := rhs - B
      have hnot_rhs : ¬ (rhs ≤ B) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head hp6_odd he6_pos hpref0 hpref1
      set pj := B / A + 1
      set pjOdd := if pj % 2 == 0 then pj + 1 else pj
      set pStart := max pMin pjOdd
      have hpStart_le : pStart ≤ p6 := max_le hp6_ge hpj_le
      have hpStart_odd : Odd pStart := by
        dsimp [pStart]
        rcases le_total pMin pjOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hpStart_17 : 17 ≤ pStart := le_max_left _ _ |>.trans' h17
      have htv_s : TailValid (mode == 1) (mode == 2) pStart [(p6, e6), (p7, e7)] :=
        ⟨hpStart_le, hp6_pr, hp6_odd, he6_pos, hp6_ns3, hp6_ns7,
          hp7_ge, hp7_pr, hp7_odd, he7_pos, hp7_ns3, hp7_ns7, trivial⟩
      have hmin_le : tailMinProd pStart 2 ≤ listProd [(p6, e6), (p7, e7)] :=
        tailMinProd_le_listProd hpStart_odd (by omega) htv_s
      have hnot1 : ¬ (curM * tailMinProd pStart 2 > MAX_M) := by
        have := (Nat.mul_le_mul_left curM hmin_le).trans hmax; omega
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
      have hlp : listProd [(p6, e6), (p7, e7)] = p6 ^ e6 * p7 ^ e7 := by simp [listProd]
      have hls : listSig [(p6, e6), (p7, e7)] = sigPow p6 e6 * sigPow p7 e7 := by simp [listSig]
      rw [hlp] at hmax hab hexc_eq
      rw [hls] at hab hexc_eq
      have hp6_hi : p6 ≤ (2 * B) / A + 2 := p6_le_p6Hi (by omega) hp7_ge hpref0 hpref1 he6_pos hab
      have hpStart_gt : B < A * pStart := by
        have hA_pos : 0 < A := by omega
        have h1 : B / A + 1 ≤ pjOdd := by dsimp [pjOdd, pj]; split_ifs <;> omega
        have h2 : B / A < pStart := by have := le_max_right pMin pjOdd; omega
        have := (Nat.div_lt_iff_lt_mul hA_pos).mp h2; linarith
      unfold checkBox at hchk
      change (if (maxGcd % Nat.gcd curM curSig != 0) = true then true
        else if rhs ≤ B then true
        else if checkAmgmTight 2 curM curSig = true then true
        else if curM * tailMinProd pStart 2 > MAX_M then true
        else if B * tailUbNum pStart 2 ≤ rhs * tailUbDen pStart 2 then true
        else
          let p6Hi := (2 * B) / A + 2
          let checkHi := !(curM * pStart * (pStart + 2) * (pStart + 2) > MAX_M)
          if mode == 1 then
            let p6Start := next1Mod6 pStart
            let checkHi1 := !(curM * p6Start * (p6Start + 2) * (p6Start + 2) > MAX_M)
            checkRem2SF1 curM curSig (6 * A) (6 * B) checkHi1 p6Start p6Hi (A * p6Start - B) (B * (p6Start + 1)) 100 &&
            checkRem2High 1 curM curSig pStart p6Hi 40
          else if mode == 2 then
            checkRem2SF2 curM curSig (2 * A) (2 * B) checkHi pStart p6Hi (A * pStart - B) (B * (pStart + 1)) 250 &&
            checkRem2High 2 curM curSig pStart p6Hi 40
          else
            checkRem2SF3 curM curSig (2 * A) (2 * B) checkHi pStart p6Hi (A * pStart - B) (B * (pStart + 1)) 250 &&
            checkRem2High 3 curM curSig pStart p6Hi 40) = true at hchk
      simp only [hgcd_f, hnot_rhs, hamgm_f, Bool.false_eq_true, hnot1, hnot2, ite_false] at hchk
      rcases hmode with rfl | rfl | rfl
      · simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hSF, hHi⟩
        by_cases he6_1 : e6 = 1
        · subst he6_1; rw [pow_one] at hmax hab hexc_eq hpref1
          have hp6_m6 := prime_mod6_of_no3 hp6_pr (by omega) hp6_odd (hp6_ns3 rfl)
          obtain ⟨hns_le, hns_m6⟩ := next1Mod6_spec hpStart_le hp6_m6
          have hns_gt : B < A * next1Mod6 pStart := by
            have : pStart ≤ next1Mod6 pStart := by dsimp only [next1Mod6]; split_ifs <;> omega
            have : A * pStart ≤ A * next1Mod6 pStart := Nat.mul_le_mul_left A this
            omega
          simp only [ModeExc, ite_true] at hexc_m
          refine checkRem2SF1_sound rfl rfl hpref0 hcs_pos hp6_pr (by omega) hp6_odd (hp6_ns3 rfl)
            hp7_ge hp7_pr hp7_odd he7_pos (hp7_ns3 rfl) hmax hab hexc_eq hexc_m hpref1 hp6_hi
            (!(curM * next1Mod6 pStart * (next1Mod6 pStart + 2) * (next1Mod6 pStart + 2) > MAX_M)) ?_
            100 (next1Mod6 pStart) hns_m6 hns_le hns_gt hSF
          intro hf; simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
          have h1 : curM * next1Mod6 pStart ≤ curM * p6 := Nat.mul_le_mul_left curM hns_le
          have h2 : next1Mod6 pStart + 2 ≤ p6 + 2 := by omega
          have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2; omega
        · exact checkRem2High_sound (Or.inl rfl) hcs_pos hp6_pr (by omega) hp6_odd (by omega) hp6_ns3 hp6_ns7 hp6_hi
            hp7_ge hp7_pr (by omega) hp7_odd he7_pos hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref1
            40 pStart hpStart_odd hpStart_le hHi
      · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hSF, hHi⟩
        by_cases he6_1 : e6 = 1
        · subst he6_1; rw [pow_one] at hmax hab hexc_eq hpref1
          simp only [ModeExc, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hexc_m
          refine checkRem2SF2_sound rfl rfl hpref0 hcs_pos hp6_pr (by omega) hp6_odd (hp6_ns7 rfl)
            hp7_ge hp7_pr hp7_odd he7_pos (hp7_ns7 rfl) hmax hab hexc_eq hexc_m hpref1 hp6_hi
            (!(curM * pStart * (pStart + 2) * (pStart + 2) > MAX_M)) ?_
            250 pStart hpStart_odd hpStart_le hpStart_gt hSF
          intro hf; simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
          have h1 : curM * pStart ≤ curM * p6 := Nat.mul_le_mul_left curM hpStart_le
          have h2 : pStart + 2 ≤ p6 + 2 := by omega
          have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2; omega
        · exact checkRem2High_sound (Or.inr (Or.inl rfl)) hcs_pos hp6_pr (by omega) hp6_odd (by omega) hp6_ns3 hp6_ns7 hp6_hi
            hp7_ge hp7_pr (by omega) hp7_odd he7_pos hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref1
            40 pStart hpStart_odd hpStart_le hHi
      · simp only [show (3 == 1) = false by decide, show (3 == 2) = false by decide, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hSF, hHi⟩
        by_cases he6_1 : e6 = 1
        · subst he6_1; rw [pow_one] at hmax hab hexc_eq hpref1
          simp only [ModeExc, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hexc_m
          subst hexc_m
          refine checkRem2SF3_sound rfl rfl hpref0 hcs_pos hp6_pr (by omega) hp6_odd
            hp7_ge hp7_pr hp7_odd he7_pos hmax hab hexc_eq hpref1 hp6_hi
            (!(curM * pStart * (pStart + 2) * (pStart + 2) > MAX_M)) ?_
            250 pStart hpStart_odd hpStart_le hpStart_gt hSF
          intro hf; simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
          have h1 : curM * pStart ≤ curM * p6 := Nat.mul_le_mul_left curM hpStart_le
          have h2 : pStart + 2 ≤ p6 + 2 := by omega
          have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2; omega
        · exact checkRem2High_sound (Or.inr (Or.inr rfl)) hcs_pos hp6_pr (by omega) hp6_odd (by omega) hp6_ns3 hp6_ns7 hp6_hi
            hp7_ge hp7_pr (by omega) hp7_odd he7_pos hp7_ns3 hp7_ns7 hmax hab hexc_eq hexc_m hpref1
            40 pStart hpStart_odd hpStart_le hHi
    · simp at hlen
  | rem + 3, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h17, hlen, htv, hmax, hab, hexc_eq, hgcd, hpref_all => by
    have hsmall86 : SIG3 * (curSig * listSig xs) ≤ 2 * P3 * (curM * listProd xs) + 86 := by
      rcases hmode with rfl | rfl | rfl
      · simp only [ModeExc, ite_true] at hexc_m; rcases hexc_m with rfl | rfl | rfl | rfl | rfl <;> omega
      · simp only [ModeExc, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hexc_m; rcases hexc_m with rfl | rfl | rfl <;> omega
      · simp only [ModeExc, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hexc_m; omega
    have hprod86 : 86 < listProd xs := listProd_gt86_of_len_ge2 h17 (by omega) htv
    rcases xs with _ | ⟨⟨p, e⟩, ys⟩
    · simp at hlen
    · have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] ((p, e) :: ys) rfl (by simp); simpa [listProd, listSig] using h
      have hys_len : ys.length = rem + 2 := by simp at hlen; omega
      have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
      have hpref1 : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e) := by
        have h := hpref_all [(p, e)] ys rfl hys_ne; simpa [listProd, listSig] using h
      have hamgm_f : checkAmgmTight (rem + 3) curM curSig = false :=
        checkAmgmTight_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hpref0 hprod86 hsmall86 hmax
      have hgcd_f : (maxGcd % Nat.gcd curM curSig != 0) = false := by
        have hdvd := hgcd curM curSig (dvd_mul_right ..) (dvd_mul_right ..)
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, hp_ns3, hp_ns7, htv_ys⟩ := htv
      set B := SIG3 * curSig
      set rhs := 2 * P3 * curM
      set A := rhs - B
      have hnot_rhs : ¬ (rhs ≤ B) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head hp_odd he_pos hpref0 hpref1
      set pj := B / A + 1
      set pjOdd := if pj % 2 == 0 then pj + 1 else pj
      set pStart := max pMin pjOdd
      have hpStart_le : pStart ≤ p := max_le hp_ge hpj_le
      have hpStart_odd : Odd pStart := by
        dsimp [pStart]
        rcases le_total pMin pjOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hpStart_17 : 17 ≤ pStart := le_max_left _ _ |>.trans' h17
      have htv_s : TailValid (mode == 1) (mode == 2) pStart ((p, e) :: ys) :=
        ⟨hpStart_le, hp_pr, hp_odd, he_pos, hp_ns3, hp_ns7, htv_ys⟩
      have hmin_le : tailMinProd pStart (rem + 3) ≤ listProd ((p, e) :: ys) := by
        rw [← hlen]; exact tailMinProd_le_listProd hpStart_odd (by omega) htv_s
      have hnot1 : ¬ (curM * tailMinProd pStart (rem + 3) > MAX_M) := by
        have := (Nat.mul_le_mul_left curM hmin_le).trans hmax; omega
      have hub : listSig ((p, e) :: ys) * tailUbDen pStart (rem + 3) <
          listProd ((p, e) :: ys) * tailUbNum pStart (rem + 3) := by
        rw [← hlen]; exact tailUb_strict hpStart_odd (by omega) htv_s (by simp)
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
      change (if (maxGcd % Nat.gcd curM curSig != 0) = true then true
        else if rhs ≤ B then true
        else if checkAmgmTight (rem + 3) curM curSig = true then true
        else if curM * tailMinProd pStart (rem + 3) > MAX_M then true
        else if B * tailUbNum pStart (rem + 3) ≤ rhs * tailUbDen pStart (rem + 3) then true
        else checkLoop (mode == 1) (mode == 2) (rem + 3) pStart curM curSig B rhs (fun np nm ns => checkBox mode maxGcd (rem + 2) np nm ns) 150) = true at hchk
      simp only [hgcd_f, hnot_rhs, hamgm_f, Bool.false_eq_true, hnot1, hnot2, ite_false] at hchk
      refine checkLoop_sound (by omega) (by omega) hp_pr (by omega) hp_odd he_pos hp_ns3 hp_ns7 htv_ys
        hmax hab hpref1 ?_ 150 pStart hpStart_odd (by omega) hpStart_le hchk
      intro hsub_chk
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      have hnm_pos : 0 < curM * p ^ e := Nat.mul_pos hcm_pos (pow_pos hp_pr.pos e)
      have hns_pos : 0 < curSig * sigPow p e := by
        have : 0 < sigPow p e := by
          have h1 := sigPow_ge_two_terms (p := p) (e := e) he_pos; have h2 := pow_pos hp_pr.pos e; omega
        exact Nat.mul_pos hcs_pos this
      have hmax' : curM * p ^ e * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax
      have hab' : 2 * P3 * (curM * p ^ e * listProd ys) < SIG3 * (curSig * sigPow p e * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab
      have hexc' : SIG3 * (curSig * sigPow p e * listSig ys) = 2 * P3 * (curM * p ^ e * listProd ys) + exc := by
        simpa [listProd, listSig, mul_assoc] using hexc_eq
      refine checkBox_sound hmode hexc_m (rem + 2) (p + 2) (curM * p ^ e) (curSig * sigPow p e) ys
        hsub_chk hnm_pos hns_pos hodd2 (by omega) hys_len htv_ys hmax' hab' hexc' ?_ ?_
      · intro d1 d2 hd1 hd2
        exact hgcd d1 d2 (by simpa [listProd, mul_assoc] using hd1) (by simpa [listSig, mul_assoc] using hd2)
      · intro pref suf hsplit hsuf
        have h := hpref_all ((p, e) :: pref) suf (by simp [hsplit]) hsuf
        simpa [listProd, listSig, mul_assoc] using h

private lemma checkSeven_sound {no3 no7 : Bool} {f : ℕ → ℕ → Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hns3_7 : no3 = true → ¬ 3 ∣ sigPow 7 b)
    (hlen : xs.length = 7) (htv : TailValid no3 no7 17 xs)
    (hmax : 7 ^ b * listProd xs ≤ MAX_M)
    (hf : f (7 ^ b) (sigPow 7 b) = true → False) :
    ∀ fuel k, 1 ≤ k → k ≤ b →
      checkSeven no3 f (7 ^ k) (sigPow 7 k) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkSeven] at hchk
  | fuel + 1, k, hk1, hkb, hchk => by
    unfold checkSeven at hchk
    have hpow_le : 7 ^ k ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hkb
    have hmin : tailMinProd 17 7 ≤ listProd xs := by
      rw [← hlen]; exact tailMinProd_le_listProd ⟨8, rfl⟩ (by decide) htv
    have hle : 7 ^ k * tailMinProd 17 7 ≤ MAX_M := (Nat.mul_le_mul hpow_le hmin).trans hmax
    have hnot : ¬ (7 ^ k * tailMinProd 17 7 > MAX_M) := by omega
    simp only [hnot, ite_false] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hkeq : k = b
    · subst hkeq
      have hno3_f : (no3 && sigPow 7 k % 3 == 0) = false := by
        cases no3
        · simp
        · simp [beq_false_of_ne (fun h0 => hns3_7 rfl (Nat.dvd_of_mod_eq_zero h0))]
      simp only [hno3_f, Bool.false_eq_true, ite_false] at hok
      exact hf hok
    · have hpe_next : 7 ^ k * 7 = 7 ^ (k + 1) := by rw [pow_succ]
      have hsp_next : sigPow 7 k + 7 ^ k * 7 = sigPow 7 (k + 1) := by rw [hpe_next, sigPow_succ]
      rw [hsp_next, hpe_next] at hrec
      exact checkSeven_sound hns3_7 hlen htv hmax hf fuel (k + 1) (by omega) (by omega) hrec

set_option maxHeartbeats 1200000 in
theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5ndvd h7dvd ha14
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0; rw [hm0, mul_zero] at hnm; exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  have h5m : ¬ 5 ∣ m := fun h => h5ndvd (h.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩)
  have h7m : 7 ∣ m := by
    have hcop73 : Nat.Coprime 7 (3 ^ a) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right a
    rw [hnm] at h7dvd; exact hcop73.dvd_mul_left.mp h7dvd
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
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl; exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩; rw [hnm] at hpn
      exact (((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a).dvd_mul_left.mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 8 := by rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  set b := m.factorization 7 with hb_def
  set q := m / 7 ^ b with hq_def
  have h7b_dvd : 7 ^ b ∣ m := Nat.ordProj_dvd m 7
  have hmq : m = 7 ^ b * q := (Nat.mul_div_cancel' h7b_dvd).symm
  have hb_pos : 1 ≤ b := (by decide : Nat.Prime 7).factorization_pos_of_dvd hm_ne h7m
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0; rw [hq0, mul_zero] at hmq; exact hm_ne hmq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_not7 : ¬ 7 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) hm_ne
  have hq_not3 : ¬ 3 ∣ q := fun h => hm_not3 (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_not5 : ¬ 5 ∣ q := fun h => h5m (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_odd : Odd q := hm_odd.of_dvd_nat ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩
  have hcop7q : Nat.Coprime (7 ^ b) q :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hq_not7).pow_left b
  have hq_pf : q.primeFactors = m.primeFactors.erase 7 := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpq, _⟩
      refine ⟨?_, hp, hpq.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩, hm_ne⟩
      rintro rfl; exact hq_not7 hpq
    · rintro ⟨hp7, hp, hpm, _⟩
      refine ⟨hp, ?_, hq_ne⟩; rw [hmq] at hpm
      exact (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr hp7).pow_right b).dvd_mul_left.mp hpm
  have h7_mem : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7m, hm_ne⟩
  have hq_card : q.primeFactors.card = 7 := by rw [hq_pf, Finset.card_erase_of_mem h7_mem, hm_card]
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have h4m_lt : 4 * m < 3 * sigma m := by
    have hsig3a := two_mul_sigma_three_pow a
    have h1 : 4 * (3 ^ a * m) < (2 * sigma (3 ^ a)) * sigma m := by rw [← hnm]; linarith [hsig_n]
    have h2 : 2 * sigma (3 ^ a) < 3 ^ (a + 1) := by omega
    have h3 : (2 * sigma (3 ^ a)) * sigma m ≤ 3 ^ (a + 1) * sigma m := Nat.mul_le_mul_right _ (le_of_lt h2)
    have h4 : 3 ^ a * (4 * m) < 3 ^ a * (3 * sigma m) := by
      have : 3 ^ (a + 1) = 3 ^ a * 3 := by rw [pow_succ]
      calc 3 ^ a * (4 * m) = 4 * (3 ^ a * m) := by ring
        _ < (2 * sigma (3 ^ a)) * sigma m := h1
        _ ≤ 3 ^ (a + 1) * sigma m := h3
        _ = 3 ^ a * (3 * sigma m) := by rw [this]; ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]; refine ⟨⟨3, hd_eq.symm⟩, ?_⟩
    have hpos3 : 0 < 3 ^ (a - 1) * m := Nat.mul_pos (pow_pos (by decide : 0 < 3) (a - 1)) hm_pos
    rw [← hd_eq]; exact lt_mul_of_one_lt_right hpos3 (by decide)
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) := sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  set excess := sigma n - 2 * n with hex_def
  have hsig_step : sigma (3 ^ a) = 3 * sigma (3 ^ (a - 1)) + 1 := by
    have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega : 1 ≤ a)
    conv_lhs => rw [← ha_sub]; exact sigma_three_pow_succ (a - 1)
  have hex_lt_sigm : excess < sigma m := by
    have h1 : sigma n = 3 * (sigma (3 ^ (a - 1)) * sigma m) + sigma m := by rw [hsig_n, hsig_step]; ring
    have h2 : 3 * (sigma (3 ^ (a - 1)) * sigma m) < 3 * (2 * (3 ^ (a - 1) * m)) :=
      Nat.mul_lt_mul_of_pos_left hd_def (by decide)
    have h3 : 3 * (2 * (3 ^ (a - 1) * m)) = 2 * n := by
      calc 3 * (2 * (3 ^ (a - 1) * m)) = 2 * (3 ^ (a - 1) * m * 3) := by ring
        _ = 2 * n := by rw [hd_eq]
    rw [h3] at h2
    exact Nat.sub_lt_left_of_lt_add hab_ineq.le (by rw [h1]; exact Nat.add_lt_add_right h2 (sigma m))
  have hex_lt_2m : excess < 2 * m := by
    have h1 : SIG3_PREV * sigma m < 2 * (P3_PREV * m) := by rw [← hsig3am_eq, ← h3am_eq]; exact hd_def
    have hS : SIG3_PREV = 2391484 := rfl
    have hP : P3_PREV = 1594323 := rfl
    rw [hS, hP] at h1; omega
  -- Extract the 7 sorted primes of q: p1 < p2 < p3 < p4 < p5 < p6 < p7
  let L := q.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = 7 := by simp [L, Finset.length_sort, hq_card]
  have hL_sort : L.Pairwise (· < ·) := q.primeFactors.sortedLT_sort.pairwise
  have hL_mem : ∀ p ∈ L, p ∈ q.primeFactors := fun p hp => (Finset.mem_sort (· ≤ ·)).mp hp
  have hL_ge11 : ∀ p ∈ L, 11 ≤ p := by
    intro p hp
    have hpf := hL_mem p hp; have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpf)
    have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hpf)
    have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hpf)
    have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hpf)
    have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
    have := hpr.two_le; obtain ⟨t, ht⟩ := hpo; omega
  have hL_prod_dvd : L.prod ∣ q := by
    have h1 : ∏ p ∈ q.primeFactors, p = L.prod := by
      simpa [L, Finset.sort_toFinset] using List.prod_toFinset id (q.primeFactors.sort_nodup (· ≤ ·))
    rw [← h1]
    have h2 : (∏ p ∈ q.primeFactors, p) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd; intro p hp
      have hpos : 0 < q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
      exact dvd_pow_self p hpos.ne'
    rwa [← Nat.prod_primeFactors_pow_factorization hq_ne] at h2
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
  have hp2_mem : p2 ∈ q.primeFactors := hL_mem p2 (by simp)
  have hp7_mem : p7 ∈ q.primeFactors := hL_mem p7 (by simp)
  have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
  have hp2_pr : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
  have hp7_pr : p7.Prime := Nat.prime_of_mem_primeFactors hp7_mem
  have hp1_dvd_q : p1 ∣ q := Nat.dvd_of_mem_primeFactors hp1_mem
  have hp2_dvd_q : p2 ∣ q := Nat.dvd_of_mem_primeFactors hp2_mem
  have hp_prod_dvd : p1 * p2 * p3 * p4 * p5 * p6 * p7 ∣ q := by
    simpa [List.prod_cons, mul_assoc] using hL_prod_dvd
  have hq_le_max : 7 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) ≤ m := by
    rw [hmq]; exact Nat.mul_le_mul_left (7 ^ b) (Nat.le_of_dvd hq_pos hp_prod_dvd)
  have hq_min_p1 : ∀ p ∈ q.primeFactors, p1 ≤ p := by
    intro p hp; rw [hL_mem_iff] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hq_max_p7 : ∀ p ∈ q.primeFactors, p ≤ p7 := by
    intro p hp; rw [hL_mem_iff] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h7b_ge7 : 7 ≤ 7 ^ b := Nat.le_self_pow (by omega) 7
  -- Lower bounds on p2..p7 and upper bound p7 ≤ 1000000
  have hp2_ge : 13 ≤ p2 := by obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat hp2_dvd_q; omega
  have hp3_ge : 17 ≤ p3 := by
    have hpr := Nat.prime_of_mem_primeFactors (hL_mem p3 (by simp))
    have hne15 : p3 ≠ 15 := by rintro rfl; norm_num at hpr
    obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p3 (by simp))); omega
  have hp4_ge : 19 ≤ p4 := by
    obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p4 (by simp))); omega
  have hp5_ge : 23 ≤ p5 := by
    have hpr := Nat.prime_of_mem_primeFactors (hL_mem p5 (by simp))
    have hne21 : p5 ≠ 21 := by rintro rfl; norm_num at hpr
    obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p5 (by simp))); omega
  have hp6_ge : 29 ≤ p6 := by
    have hpr := Nat.prime_of_mem_primeFactors (hL_mem p6 (by simp))
    have hne25 : p6 ≠ 25 := by rintro rfl; norm_num at hpr
    have hne27 : p6 ≠ 27 := by rintro rfl; norm_num at hpr
    obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p6 (by simp))); omega
  have hp7_ge : 31 ≤ p7 := by obtain ⟨t, ht⟩ := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp7_mem); omega
  have hd6_ge : 30808063 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
    have h12 : 11 * 13 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge hp2_ge
    have h123 : 2431 ≤ p1 * p2 * p3 := le_trans (by norm_num) (Nat.mul_le_mul h12 hp3_ge)
    have h1234 : 46189 ≤ p1 * p2 * p3 * p4 := le_trans (by norm_num) (Nat.mul_le_mul h123 hp4_ge)
    have h12345 : 1062347 ≤ p1 * p2 * p3 * p4 * p5 := le_trans (by norm_num) (Nat.mul_le_mul h1234 hp5_ge)
    exact le_trans (by norm_num) (Nat.mul_le_mul h12345 hp6_ge)
  have hd7_ge : 955049953 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 :=
    le_trans (by norm_num) (Nat.mul_le_mul hd6_ge hp7_ge)
  have hp7_le : p7 ≤ 1000000 := by
    by_contra hgt
    have h1 : 7 * (30808063 * 1000000) < 7 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := by
      have hs1 : 30808063 * 1000000 < 30808063 * p7 := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      have hs2 : 30808063 * p7 ≤ p1 * p2 * p3 * p4 * p5 * p6 * p7 := Nat.mul_le_mul_right p7 hd6_ge
      calc 7 * (30808063 * 1000000) < 7 * (p1 * p2 * p3 * p4 * p5 * p6 * p7) :=
            Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs1 hs2) (by decide)
        _ ≤ 7 ^ b * (p1 * p2 * p3 * p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ h7b_ge7
    have hbig : MAX_M < 7 * (30808063 * 1000000) := by norm_num [MAX_M]
    omega
  -- Prove 2 ∣ excess (since m cannot be a square)
  have h2_dvd_ex : 2 ∣ excess := by
    have h2_sigm : 2 ∣ sigma m := by
      by_contra hnot2
      have hall_ge2 : ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p := by
        intro p hp
        have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
        have hfac_eq : q.factorization p = m.factorization p := by
          have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
          rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_of_ne hne7, zero_add]
        have hpos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpm))
        have hnot_odd : ¬ Odd (m.factorization p) := by
          intro hodd_e
          have h2p : 2 ∣ sigma (p ^ m.factorization p) := by
            rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hpm)]
            exact two_dvd_sigPow_of_odd_odd (hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)) hodd_e
          exact hnot2 (h2p.trans (dvd_sigma_of_mem_primeFactors hm_ne hpm))
        rw [Nat.not_odd_iff_even] at hnot_odd; obtain ⟨t, ht⟩ := hnot_odd; omega
      have hsq_dvd : (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 ∣ q := by
        have h1 : (∏ p ∈ q.primeFactors, p) ^ 2 = (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 := by
          have h2 : ∏ p ∈ q.primeFactors, p = [p1, p2, p3, p4, p5, p6, p7].prod := by
            have hnod : L.Nodup := q.primeFactors.sort_nodup (· ≤ ·)
            have hto : L.toFinset = q.primeFactors := q.primeFactors.sort_toFinset (· ≤ ·)
            rw [hL_eq] at hnod hto; simpa [hto] using List.prod_toFinset id hnod
          rw [h2]; simp [List.prod_cons, mul_assoc]
        rw [← h1, ← Finset.prod_pow]
        have h3 : (∏ p ∈ q.primeFactors, p ^ 2) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hall_ge2 p hp))
        rwa [← Nat.prod_primeFactors_pow_factorization hq_ne] at h3
      have hle_sq : 7 * (955049953 * 955049953) ≤ m := by
        have h1 : 955049953 * 955049953 ≤ (p1 * p2 * p3 * p4 * p5 * p6 * p7) ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul hd7_ge hd7_ge
        rw [hmq]; exact Nat.mul_le_mul h7b_ge7 (h1.trans (Nat.le_of_dvd hq_pos hsq_dvd))
      have hbig : MAX_M < 7 * (955049953 * 955049953) := by norm_num [MAX_M]
      omega
    exact Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right h2_sigm _) (dvd_mul_right 2 n)
  -- Upper bound p1 ≤ 52 from 4 * m < 3 * sigma m
  have hp1_le : p1 ≤ 52 := by
    by_contra hgt
    have hsig7 : sigma (7 ^ b) * 6 < 7 ^ b * 7 := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 7)]; exact sigPow_mul_pred_lt (by decide) (le_refl 7)
    have hsigq := sigma_prod_bound_q hq_ne (by omega) hq_min_p1
    rw [hq_card] at hsigq
    have hsigm : sigma m = sigma (7 ^ b) * sigma q := by rw [hmq, sigma_mul_of_coprime hcop7q]
    have h1 : sigma m * (6 * (p1 - 1) ^ 7) < m * (7 * p1 ^ 7) := by
      have hpos : 0 < q * p1 ^ 7 := Nat.mul_pos hq_pos (pow_pos (by omega) 7)
      have hmul : (sigma (7 ^ b) * 6) * (sigma q * (p1 - 1) ^ 7) < (7 ^ b * 7) * (q * p1 ^ 7) := by
        calc (sigma (7 ^ b) * 6) * (sigma q * (p1 - 1) ^ 7)
            ≤ (sigma (7 ^ b) * 6) * (q * p1 ^ 7) := Nat.mul_le_mul_left _ hsigq
          _ < (7 ^ b * 7) * (q * p1 ^ 7) := Nat.mul_lt_mul_of_pos_right hsig7 hpos
      rw [hsigm, hmq]
      calc sigma (7 ^ b) * sigma q * (6 * (p1 - 1) ^ 7)
          = (sigma (7 ^ b) * 6) * (sigma q * (p1 - 1) ^ 7) := by ring
        _ < (7 ^ b * 7) * (q * p1 ^ 7) := hmul
        _ = 7 ^ b * q * (7 * p1 ^ 7) := by ring
    have h2 : 8 * (p1 - 1) ^ 7 < 7 * p1 ^ 7 := by
      have h6p : 0 < 6 * (p1 - 1) ^ 7 := Nat.mul_pos (by decide) (pow_pos (by omega) 7)
      have h3 : (3 * m) * (8 * (p1 - 1) ^ 7) < (3 * m) * (7 * p1 ^ 7) := by
        calc (3 * m) * (8 * (p1 - 1) ^ 7) = (4 * m) * (6 * (p1 - 1) ^ 7) := by ring
          _ < (3 * sigma m) * (6 * (p1 - 1) ^ 7) := Nat.mul_lt_mul_of_pos_right h4m_lt h6p
          _ = 3 * (sigma m * (6 * (p1 - 1) ^ 7)) := by ring
          _ < 3 * (m * (7 * p1 ^ 7)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = (3 * m) * (7 * p1 ^ 7) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨t, ht⟩ : ∃ t, p1 = t + 53 := ⟨p1 - 53, by omega⟩
    have hsub : p1 - 1 = t + 52 := by omega
    rw [hsub, ht] at h2
    have hdiff : 8 * (t + 52) ^ 7 = 7 * (t + 53) ^ 7 +
        (1595641365 + 21100445863 * t + 2399539905 * t ^ 2 + 114084635 * t ^ 3 +
         2895375 * t ^ 4 + 41349 * t ^ 5 + 315 * t ^ 6 + t ^ 7) := by ring
    have hge : 7 * (t + 53) ^ 7 ≤ 8 * (t + 52) ^ 7 := by rw [hdiff]; exact Nat.le_add_right _ _
    exact Nat.not_lt_of_ge hge h2
  -- Split q = p1 ^ e1 * q_rest for p2 ≤ 157 and GoodDivP
  set e1 := q.factorization p1
  have he1_pos : 1 ≤ e1 := hp1_pr.factorization_pos_of_dvd hq_ne hp1_dvd_q
  set q_rest := q / p1 ^ e1
  have hq_split : q = p1 ^ e1 * q_rest := (Nat.mul_div_cancel' (Nat.ordProj_dvd q p1)).symm
  have hqr_pos : 0 < q_rest := by
    by_contra h0; have : q_rest = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hq_split; omega
  have hqr_ne : q_rest ≠ 0 := hqr_pos.ne'
  have hqr_notp1 : ¬ p1 ∣ q_rest := Nat.not_dvd_ordCompl hp1_pr hq_ne
  have hcop_p1_qr : Nat.Coprime (p1 ^ e1) q_rest := (hp1_pr.coprime_iff_not_dvd.mpr hqr_notp1).pow_left e1
  have hqr_pf : q_rest.primeFactors = q.primeFactors.erase p1 := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpqr, _⟩
      refine ⟨?_, hp, hpqr.trans ⟨p1 ^ e1, by rw [mul_comm]; exact hq_split⟩, hq_ne⟩
      rintro rfl; exact hqr_notp1 hpqr
    · rintro ⟨hpp1, hp, hpq, _⟩
      refine ⟨hp, ?_, hqr_ne⟩; rw [hq_split] at hpq
      exact (((Nat.coprime_primes hp hp1_pr).mpr hpp1).pow_right e1).dvd_mul_left.mp hpq
  have hqr_card : q_rest.primeFactors.card = 6 := by rw [hqr_pf, Finset.card_erase_of_mem hp1_mem, hq_card]
  have hqr_min_p2 : ∀ p ∈ q_rest.primeFactors, p2 ≤ p := by
    intro p hp; rw [hqr_pf, Finset.mem_erase] at hp
    have hmem := (hL_mem_iff p).mp hp.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp2_le : p2 ≤ 157 := by
    by_contra hgt
    have hsig7 : sigma (7 ^ b) * 6 < 7 ^ b * 7 := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 7)]; exact sigPow_mul_pred_lt (by decide) (le_refl 7)
    have hsigp1 : sigma (p1 ^ e1) * 10 < p1 ^ e1 * 11 := by
      rw [sigma_prime_pow_eq hp1_pr]; exact sigPow_mul_pred_lt (by decide) hp1_ge
    have hsigqr := sigma_prod_bound_q hqr_ne (by omega) hqr_min_p2
    rw [hqr_card] at hsigqr
    have hsigm : sigma m = sigma (7 ^ b) * (sigma (p1 ^ e1) * sigma q_rest) := by
      rw [hmq, sigma_mul_of_coprime hcop7q, hq_split, sigma_mul_of_coprime hcop_p1_qr]
    have h1 : sigma m * (60 * (p2 - 1) ^ 6) < m * (77 * p2 ^ 6) := by
      have h12 : (sigma (7 ^ b) * 6) * (sigma (p1 ^ e1) * 10) < (7 ^ b * 7) * (p1 ^ e1 * 11) :=
        Nat.mul_lt_mul'' hsig7 hsigp1
      have hpos : 0 < q_rest * p2 ^ 6 := Nat.mul_pos hqr_pos (pow_pos (by omega) 6)
      have hmul : ((sigma (7 ^ b) * 6) * (sigma (p1 ^ e1) * 10)) * (sigma q_rest * (p2 - 1) ^ 6) <
          ((7 ^ b * 7) * (p1 ^ e1 * 11)) * (q_rest * p2 ^ 6) := by
        calc ((sigma (7 ^ b) * 6) * (sigma (p1 ^ e1) * 10)) * (sigma q_rest * (p2 - 1) ^ 6)
            ≤ ((sigma (7 ^ b) * 6) * (sigma (p1 ^ e1) * 10)) * (q_rest * p2 ^ 6) := Nat.mul_le_mul_left _ hsigqr
          _ < ((7 ^ b * 7) * (p1 ^ e1 * 11)) * (q_rest * p2 ^ 6) := Nat.mul_lt_mul_of_pos_right h12 hpos
      rw [hsigm, hmq, hq_split]
      calc sigma (7 ^ b) * (sigma (p1 ^ e1) * sigma q_rest) * (60 * (p2 - 1) ^ 6)
          = ((sigma (7 ^ b) * 6) * (sigma (p1 ^ e1) * 10)) * (sigma q_rest * (p2 - 1) ^ 6) := by ring
        _ < ((7 ^ b * 7) * (p1 ^ e1 * 11)) * (q_rest * p2 ^ 6) := hmul
        _ = 7 ^ b * (p1 ^ e1 * q_rest) * (77 * p2 ^ 6) := by ring
    have h2 : 80 * (p2 - 1) ^ 6 < 77 * p2 ^ 6 := by
      have h60p : 0 < 60 * (p2 - 1) ^ 6 := Nat.mul_pos (by decide) (pow_pos (by omega) 6)
      have h3 : (3 * m) * (80 * (p2 - 1) ^ 6) < (3 * m) * (77 * p2 ^ 6) := by
        calc (3 * m) * (80 * (p2 - 1) ^ 6) = (4 * m) * (60 * (p2 - 1) ^ 6) := by ring
          _ < (3 * sigma m) * (60 * (p2 - 1) ^ 6) := Nat.mul_lt_mul_of_pos_right h4m_lt h60p
          _ = 3 * (sigma m * (60 * (p2 - 1) ^ 6)) := by ring
          _ < 3 * (m * (77 * p2 ^ 6)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = (3 * m) * (77 * p2 ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨t, ht⟩ : ∃ t, p2 = t + 158 := ⟨p2 - 158, by omega⟩
    have hsub : p2 - 1 = t + 157 := by omega
    rw [hsub, ht] at h2
    have hdiff : 80 * (t + 157) ^ 6 = 77 * (t + 158) ^ 6 +
        (150765708432 + 295514624544 * t + 9290344320 * t ^ 2 +
         117588320 * t ^ 3 + 745380 * t ^ 4 + 2364 * t ^ 5 + 3 * t ^ 6) := by ring
    have hge : 77 * (t + 158) ^ 6 ≤ 80 * (t + 157) ^ 6 := by rw [hdiff]; exact Nat.le_add_right _ _
    exact Nat.not_lt_of_ge hge h2
  -- Enumerate the 11 possible values of p1 and extract checkBase4One
  have hp1_cases : p1 = 11 ∨ p1 = 13 ∨ p1 = 17 ∨ p1 = 19 ∨ p1 = 23 ∨ p1 = 29 ∨
      p1 = 31 ∨ p1 = 37 ∨ p1 = 41 ∨ p1 = 43 ∨ p1 = 47 := by
    interval_cases p1 <;> first | (simp; done) | (norm_num at hp1_pr)
  have hchk_parts := checkBase4All_ok
  unfold checkBase4All at hchk_parts
  obtain ⟨hchk_parts, hB47⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB43⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB41⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB37⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB31⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB29⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB23⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB19⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hchk_parts, hB17⟩ := Bool.and_eq_true_iff.mp hchk_parts
  obtain ⟨hB11, hB13⟩ := Bool.and_eq_true_iff.mp hchk_parts
  have hbase_87 : ∀ k, 87 ≤ k → k ≤ 2100 → ReachP p1 4 k := by
    intro k hk_lo hk_hi
    rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reachP_of_checkBase4One (by decide) hB11 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB13 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB17 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB19 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB23 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB29 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB31 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB37 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB41 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB43 hk_hi (by omega)
    · exact reachP_of_checkBase4One (by decide) hB47 hk_hi (by omega)
  have hp1_le47 : p1 ≤ 47 := by rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Split on 87 ≤ excess vs excess < 87
  by_cases hex_ge87 : 87 ≤ excess
  · -- ALGEBRAIC COVERING: one single coversP_of_goodDiv call covers [87, 2 * m]!
    set r7 := (b - 1) % 2
    set b_ev := b - 1 - r7
    have hb_split : b = 1 + r7 + b_ev := by omega
    have h7r7_le : 7 ^ r7 ≤ 7 := by
      have : r7 ≤ 1 := by omega
      interval_cases r7 <;> norm_num
    set rp1 := (e1 - 1) % 2
    set e1_ev := e1 - 1 - rp1
    have he1_split : e1 = 1 + rp1 + e1_ev := by omega
    have hp1r_le : p1 ^ rp1 ≤ 47 := by
      have : rp1 ≤ 1 := by omega
      interval_cases rp1
      · norm_num
      · simpa using hp1_le47
    have hp2_qr : p2 ∣ q_rest := by
      have hcop : Nat.Coprime p2 (p1 ^ e1) := ((Nat.coprime_primes hp2_pr hp1_pr).mpr (by omega)).pow_right e1
      rw [hq_split] at hp2_dvd_q; exact hcop.dvd_mul_left.mp hp2_dvd_q
    set q_rest2 := q_rest / p2
    have hqr_2 : q_rest = p2 * q_rest2 := (Nat.mul_div_cancel' hp2_qr).symm
    have hqr2_pos : 0 < q_rest2 := by
      by_contra h0; have : q_rest2 = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hqr_2; omega
    set Dt := 7 ^ b_ev * (p1 ^ e1_ev * q_rest2)
    have hDt_pos : 0 < Dt := Nat.mul_pos (pow_pos (by decide : 0 < 7) b_ev) (Nat.mul_pos (pow_pos hp1_pr.pos e1_ev) hqr2_pos)
    have hm_Dt : m = 7 * 7 ^ r7 * p1 * p1 ^ rp1 * p2 * Dt := by
      rw [hmq, hq_split, hqr_2, hb_split, he1_split]
      simp only [pow_add, pow_one]; dsimp [Dt]; ring
    have hDt_not3 : ¬ 3 ∣ Dt := fun h3 => hm_not3 (h3.trans ⟨7 * 7 ^ r7 * p1 * p1 ^ rp1 * p2, by rw [mul_comm]; exact hm_Dt⟩)
    have hDt_dvd_m : 7 * p1 * Dt ∣ m := by
      rw [hm_Dt]; exact ⟨7 ^ r7 * p1 ^ rp1 * p2, by ring⟩
    have hDt_lt_m : 7 * p1 * Dt < m := by
      rw [hm_Dt]
      have hpos1 : 0 < 7 * p1 * Dt := Nat.mul_pos (Nat.mul_pos (by decide) hp1_pr.pos) hDt_pos
      have hgt1 : 1 < 7 ^ r7 * p1 ^ rp1 * p2 := by
        have h1 : 1 ≤ 7 ^ r7 := pow_pos (by decide : 0 < 7) r7
        have h2 : 1 ≤ p1 ^ rp1 := pow_pos hp1_pr.pos rp1
        have h3 : 1 * 1 * 13 ≤ 7 ^ r7 * p1 ^ rp1 * p2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hp2_ge
        omega
      have heq : 7 * 7 ^ r7 * p1 * p1 ^ rp1 * p2 * Dt = (7 * p1 * Dt) * (7 ^ r7 * p1 ^ rp1 * p2) := by ring
      rw [heq]; exact lt_mul_of_one_lt_right hpos1 hgt1
    have hqr2_not7 : ¬ 7 ∣ q_rest2 := by
      intro h
      have h1 : q_rest2 ∣ q_rest := ⟨p2, by rw [mul_comm]; exact hqr_2⟩
      have h2 : q_rest ∣ q := ⟨p1 ^ e1, by rw [mul_comm]; exact hq_split⟩
      exact hq_not7 (h.trans (h1.trans h2))
    have hqr2_notp1 : ¬ p1 ∣ q_rest2 := fun h => hqr_notp1 (h.trans ⟨p2, by rw [mul_comm]; exact hqr_2⟩)
    have hDt_ev7 : Even (Dt.factorization 7) := by
      have hfac : Dt.factorization 7 = b_ev := by
        dsimp [Dt]
        rw [Nat.factorization_mul (by positivity) (Nat.mul_pos (pow_pos hp1_pr.pos e1_ev) hqr2_pos).ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_same,
          Nat.factorization_mul (pow_pos hp1_pr.pos e1_ev).ne' hqr2_pos.ne', Finsupp.add_apply,
          hp1_pr.factorization_pow, Finsupp.single_eq_of_ne (by omega : (7 : ℕ) ≠ p1),
          Nat.factorization_eq_zero_of_not_dvd hqr2_not7, add_zero, add_zero]
      rw [hfac]; exact ⟨(b - 1) / 2, by omega⟩
    have hDt_evp1 : Even (Dt.factorization p1) := by
      have hfac : Dt.factorization p1 = e1_ev := by
        dsimp [Dt]
        rw [Nat.factorization_mul (by positivity) (Nat.mul_pos (pow_pos hp1_pr.pos e1_ev) hqr2_pos).ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_of_ne (by omega : p1 ≠ 7),
          Nat.factorization_mul (pow_pos hp1_pr.pos e1_ev).ne' hqr2_pos.ne', Finsupp.add_apply,
          hp1_pr.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hqr2_notp1, zero_add, add_zero]
      rw [hfac]; exact ⟨(e1 - 1) / 2, by omega⟩
    have hDt_pf : ∀ p ∈ Dt.primeFactors, p ≠ 7 → p ≠ p1 → p ≤ 1400000 := by
      intro p hp hp7 hpp1
      have hpq : p ∈ q.primeFactors := by
        rw [Nat.mem_primeFactors] at hp ⊢
        have hpm : p ∣ m := hp.2.1.trans (dvd_trans (dvd_mul_left Dt (7 * p1)) hDt_dvd_m)
        rw [hmq] at hpm
        have hcop : Nat.Coprime p (7 ^ b) := ((Nat.coprime_primes hp.1 (by decide : Nat.Prime 7)).mpr hp7).pow_right b
        exact ⟨hp.1, hcop.dvd_mul_left.mp hpm, hq_ne⟩
      exact ((hq_max_p7 p hpq).trans hp7_le).trans (by decide)
    have hBU : 87 * 1400000 + 87 ≤ 2100 * 3 ^ 10 := by norm_num
    obtain ⟨A, hA_dvd, hA_cov⟩ := coversP_of_goodDiv hp1_pr hp1_ge hp1_le47 (by decide) hBU hbase_87 Dt
      ⟨hDt_pos, hDt_not3, hDt_ev7, hDt_evp1, hDt_pf⟩
    have hm_le_Dt : m ≤ 16993837 * Dt := by
      rw [hm_Dt]
      have h1 : 7 * 7 ^ r7 ≤ 49 := by omega
      have h2 : p1 * p1 ^ rp1 ≤ 47 * 47 := Nat.mul_le_mul hp1_le47 hp1r_le
      have h3 : 7 * 7 ^ r7 * p1 * p1 ^ rp1 * p2 ≤ 16993837 := by
        have h12 : (7 * 7 ^ r7) * (p1 * p1 ^ rp1) ≤ 49 * (47 * 47) := Nat.mul_le_mul h1 h2
        have h123 := Nat.mul_le_mul h12 hp2_le
        have : 7 * 7 ^ r7 * p1 * p1 ^ rp1 * p2 = (7 * 7 ^ r7) * (p1 * p1 ^ rp1) * p2 := by ring
        omega
      exact Nat.mul_le_mul_right Dt h3
    have hex_le_Dt : excess ≤ Dt * (2100 * 3 ^ 10) := by
      have hU : 2100 * 3 ^ 10 = 124002900 := by norm_num
      rw [hU]; omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hA_cov excess hex_ge87 hex_le_Dt
    have hA_prop : A ⊆ n.properDivisors := by
      intro z hz
      have hzd : z ∣ 3 ^ 14 * 7 * p1 * Dt := hA_dvd z hz
      rw [Nat.mem_properDivisors]
      refine ⟨hzd.trans (by rw [hnm, ha14]; calc 3 ^ 14 * 7 * p1 * Dt = 3 ^ 14 * (7 * p1 * Dt) := by ring
          _ ∣ 3 ^ 14 * m := Nat.mul_dvd_mul_left _ hDt_dvd_m), ?_⟩
      have hz_le : z ≤ 3 ^ 14 * 7 * p1 * Dt := Nat.le_of_dvd (by positivity) hzd
      have hlt : 3 ^ 14 * 7 * p1 * Dt < 3 ^ 14 * m := by
        have : 3 ^ 14 * 7 * p1 * Dt = 3 ^ 14 * (7 * p1 * Dt) := by ring
        rw [this]; exact Nat.mul_lt_mul_of_pos_left hDt_lt_m (by positivity)
      rw [hnm, ha14]; omega
    exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hA_prop) hs_sum hab_ineq
  · -- excess < 87: first check if baseSetP p1 4 already covers excess!
    have hex_lt87 : excess < 87 := by omega
    have hex_mod2 : excess % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_ex
    have hbase4_prop : baseSetP p1 4 ⊆ n.properDivisors := by
      intro z hz
      have hz14 : z ∈ baseSetP p1 14 := baseSetP_mono (by decide : 4 ≤ 14) hz
      have hzd : z ∣ 3 ^ 14 * 7 * p1 := mem_baseSetP_dvd hz14
      have h7p1_dvd : 7 * p1 ∣ m := by
        rw [hmq]; exact Nat.mul_dvd_mul (dvd_pow_self 7 (by omega)) hp1_dvd_q
      have h7p1_lt : 7 * p1 < m := by
        have hp2_gt1 : 1 < q_rest := by
          have : p2 ≤ q_rest := Nat.le_of_dvd hqr_pos (by
            have hcop : Nat.Coprime p2 (p1 ^ e1) := ((Nat.coprime_primes hp2_pr hp1_pr).mpr (by omega)).pow_right e1
            rw [hq_split] at hp2_dvd_q; exact hcop.dvd_mul_left.mp hp2_dvd_q)
          omega
        have h1 : 7 * p1 ≤ 7 ^ b * p1 ^ e1 := Nat.mul_le_mul h7b_ge7 (Nat.le_self_pow (by omega) p1)
        have h2 : 7 ^ b * p1 ^ e1 * 1 < 7 ^ b * p1 ^ e1 * q_rest := Nat.mul_lt_mul_of_pos_left hp2_gt1 (by positivity)
        rw [hmq, hq_split, ← mul_assoc]
        exact lt_of_le_of_lt (by simpa only [mul_one] using h1) h2
      rw [Nat.mem_properDivisors]
      refine ⟨hzd.trans (by rw [hnm, ha14, mul_assoc]; exact Nat.mul_dvd_mul_left _ h7p1_dvd), ?_⟩
      have hz_le : z ≤ 3 ^ 14 * 7 * p1 := Nat.le_of_dvd (by positivity) hzd
      have hlt : 3 ^ 14 * 7 * p1 < 3 ^ 14 * m := by
        rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h7p1_lt (by positivity)
      rw [hnm, ha14]; omega
    -- Helper: if excess is NOT in the prime-specific exception list, baseSetP p1 4 proves Pseudoperfect!
    have hfinish_of_reach : ReachP p1 4 excess → n.Pseudoperfect := by
      rintro ⟨s, hs_sub, hs_sum⟩
      exact pseudoperfect_of_excess_subset hn_pos s (hs_sub.trans hbase4_prop) hs_sum hab_ineq
    -- Extract that either n.Pseudoperfect OR (17 ≤ p1 and excess is in the exact exception list)
    have hbad : (17 ≤ p1 ∧ (excess = 2 ∨ excess = 14 ∨ excess = 26 ∨ excess = 62 ∨ excess = 86)) ∨
        (17 ≤ p1 ∧ (excess = 6 ∨ excess = 18 ∨ excess = 54)) ∨
        ((p1 = 19 ∨ p1 = 37 ∨ p1 = 43 ∨ p1 = 47) ∧ excess = 42) ∨
        n.Pseudoperfect := by
      have h11_ex : p1 = 11 → 11 ∣ excess := by
        rintro rfl
        have h11_n : 11 ∣ n := hp1_dvd_q.trans (dvd_trans (dvd_mul_left q (7 ^ b)) (by rw [← hmq, hnm]; exact dvd_mul_left m (3 ^ a)))
        have h11_sig : 11 ∣ sigma n := by
          rw [hsig_n, hsig3a_eq]; exact dvd_mul_of_dvd_left (by norm_num [SIG3] : 11 ∣ SIG3) _
        exact Nat.dvd_sub h11_sig (dvd_mul_of_dvd_right h11_n 2)
      have h13_ex : p1 = 13 → 13 ∣ excess := by
        rintro rfl
        have h13_n : 13 ∣ n := hp1_dvd_q.trans (dvd_trans (dvd_mul_left q (7 ^ b)) (by rw [← hmq, hnm]; exact dvd_mul_left m (3 ^ a)))
        have h13_sig : 13 ∣ sigma n := by
          rw [hsig_n, hsig3a_eq]; exact dvd_mul_of_dvd_left (by norm_num [SIG3] : 13 ∣ SIG3) _
        exact Nat.dvd_sub h13_sig (dvd_mul_of_dvd_right h13_n 2)
      rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases hm : excess ∈ ([2, 6, 26] : List ℕ)
        · have h11 := h11_ex rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h <;> rw [h] at h11 <;> norm_num at h11
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB11 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 18] : List ℕ)
        · have h13 := h13_ex rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h <;> rw [h] at h13 <;> norm_num at h13
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB13 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB17 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 42] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, h⟩))
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB19 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB23 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB29 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26, 54] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inr h)⟩)
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB31 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26, 42] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), h⟩))
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB37 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26, 86] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB41 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26, 42] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩))
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB43 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
      · by_cases hm : excess ∈ ([2, 6, 14, 18, 26, 42, 62] : List ℕ)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h | h
          · exact Or.inl ⟨by decide, Or.inl h⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inl h⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inl h)⟩
          · exact Or.inr (Or.inl ⟨by decide, Or.inr (Or.inl h)⟩)
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inl h))⟩
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩))
          · exact Or.inl ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
        · exact Or.inr (Or.inr (Or.inr (hfinish_of_reach (reachP_of_checkBase4One (by decide) hB47 (by omega) (fun _ => ⟨hex_mod2, hm⟩)))))
    rcases hbad with ⟨hp1_17, hm1⟩ | ⟨hp1_17, hm2⟩ | ⟨hp1_m3, hm3⟩ | hpp
    · -- MODE 1: 17 ≤ p1, excess ∈ {2, 14, 26, 62, 86} => ¬ 3 ∣ sigma m, refute via ok1!
      exfalso
      have h3sig_not : ¬ 3 ∣ sigma m := by
        intro h3s
        have h3ex : 3 ∣ excess := Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right h3s _) (dvd_mul_of_dvd_right h3dvd 2)
        rcases hm1 with h | h | h | h | h <;> rw [h] at h3ex <;> norm_num at h3ex
      let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
      have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
      have hq_fac_eq : ∀ p ∈ q.primeFactors, q.factorization p = m.factorization p := by
        intro p hp; have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
        rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_of_ne hne7, zero_add]
      have hns3_all : ∀ p ∈ m.primeFactors, ¬ 3 ∣ sigPow p (m.factorization p) := by
        intro p hp h3p
        have hpp : sigma (p ^ m.factorization p) = sigPow p (m.factorization p) :=
          sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp) (m.factorization p)
        exact h3sig_not ((hpp.symm ▸ h3p).trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
      have hxs_tv : TailValid true false 17 xs := by
        apply tailValid_of_sorted
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          exact hp1_17.trans (hq_min_p1 p hp)
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
          refine ⟨Nat.prime_of_mem_primeFactors hp, hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)),
            fun _ => by rw [hq_fac_eq p hp]; exact hns3_all p hpm, fun h => by simp at h⟩
        · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
      have hxs_prod : listProd xs = q := by
        have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) = (L0.map (fun p => p ^ q.factorization p)).prod := by
          intro L0; induction L0 with | nil => simp [listProd] | cons p ps ih => simp [listProd, ih]
        rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
        exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
      have hxs_sig : listSig xs = sigma q := by rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
      have hsig_m : sigma m = sigPow 7 b * sigma q := by
        rw [hmq, sigma_mul_of_coprime hcop7q, sigma_prime_pow_eq (by decide : Nat.Prime 7)]
      have hmax_xs : 7 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
      have hab_xs : 2 * P3 * (7 ^ b * listProd xs) < SIG3 * (sigPow 7 b * listSig xs) := by
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq; simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
      have hexc_xs : SIG3 * (sigPow 7 b * listSig xs) = 2 * P3 * (7 ^ b * listProd xs) + excess := by
        have h1 : sigma n = 2 * n + excess := by omega
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at h1
        rw [hxs_prod, hxs_sig]; linarith
      have hchk : checkSeven true (checkBox 1 (7 * 13 * 31 * 43) 7 17) (7 ^ 1) (sigPow 7 1) 8 = true := by
        simpa [pow_one, sigPow_one] using ok1
      refine checkSeven_sound (fun _ => hns3_all 7 h7_mem) hxs_len hxs_tv hmax_xs ?_ 8 1 (by decide) hb_pos hchk
      intro hbox_ok
      have hsig7_pos : 0 < sigPow 7 b :=
        lt_of_lt_of_le (pow_pos (by decide : 0 < 7) b)
          ((Nat.le_add_left (7 ^ b) (7 ^ (b - 1))).trans (sigPow_ge_two_terms (p := 7) (e := b) hb_pos))
      refine checkBox_sound (Or.inl rfl) (by simpa [ModeExc] using hm1) 7 17 (7 ^ b) (sigPow 7 b) xs hbox_ok
        (pow_pos (by decide : 0 < 7) b) hsig7_pos ⟨8, rfl⟩ (by decide) hxs_len hxs_tv hmax_xs hab_xs hexc_xs ?_ ?_
      · intro d1 d2 hd1 hd2
        rw [hxs_prod, ← hmq] at hd1; rw [hxs_sig, ← hsig_m] at hd2
        set g := Nat.gcd d1 d2
        have hg_m : g ∣ m := (Nat.gcd_dvd_left d1 d2).trans hd1
        have hg_sm : g ∣ sigma m := (Nat.gcd_dvd_right d1 d2).trans hd2
        have hg_ex : g ∣ excess := Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right hg_sm _)
          (dvd_mul_of_dvd_right (hg_m.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩) 2)
        have hcop2 : Nat.Coprime g 2 := Nat.Coprime.symm ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr
          (fun h2 => by obtain ⟨t, ht⟩ := hm_odd.of_dvd_nat hg_m; omega))
        rcases hm1 with h | h | h | h | h <;> rw [h] at hg_ex
        · have : g ∣ 1 := hcop2.dvd_of_dvd_mul_left (hg_ex : g ∣ 2 * 1); exact this.trans (one_dvd _)
        · have : g ∣ 7 := hcop2.dvd_of_dvd_mul_left (hg_ex : g ∣ 2 * 7); exact this.trans (by decide : 7 ∣ 7 * 13 * 31 * 43)
        · have : g ∣ 13 := hcop2.dvd_of_dvd_mul_left (hg_ex : g ∣ 2 * 13); exact this.trans (by decide : 13 ∣ 7 * 13 * 31 * 43)
        · have : g ∣ 31 := hcop2.dvd_of_dvd_mul_left (hg_ex : g ∣ 2 * 31); exact this.trans (by decide : 31 ∣ 7 * 13 * 31 * 43)
        · have : g ∣ 43 := hcop2.dvd_of_dvd_mul_left (hg_ex : g ∣ 2 * 43); exact this.trans (by decide : 43 ∣ 7 * 13 * 31 * 43)
      · intro pref suf hsplit hsuf
        obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
        have hprod_split : listProd pref * listProd suf = q := by rw [← listProd_append, ← hsplit, hxs_prod]
        have hpref_lt_q : listProd pref < q := by
          rw [← hprod_split]; exact lt_mul_of_one_lt_right (listProd_pos hpref_tv) (listProd_gt_one hsuf_tv hsuf)
        have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
        have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
        set d := 7 ^ b * listProd pref
        have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (7 ^ b) hpref_dvd_q
        have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
        have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) := sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr
          ⟨by rw [hnm]; exact Nat.mul_dvd_mul_left _ hd_dvd_m, by rw [hnm]; exact Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩))
        rw [sigma_mul_of_coprime (hcop3m.coprime_dvd_right hd_dvd_m), hsig3a_eq, h3a_eq,
          show d = 7 ^ b * listProd pref from rfl, sigma_mul_of_coprime (hcop7q.coprime_dvd_right hpref_dvd_q),
          sigma_prime_pow_eq (by decide : Nat.Prime 7), ← hpref_sig] at h3d_def
        simpa [d, mul_assoc] using h3d_def
    · -- MODE 2: 17 ≤ p1, excess ∈ {6, 18, 54} => ¬ 7 ∣ sigma m, refute via ok2!
      exfalso
      have h7sig_not : ¬ 7 ∣ sigma m := by
        intro h7s
        have h7ex : 7 ∣ excess := Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right h7s _) (dvd_mul_of_dvd_right h7dvd 2)
        rcases hm2 with h | h | h <;> rw [h] at h7ex <;> norm_num at h7ex
      let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
      have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
      have hq_fac_eq : ∀ p ∈ q.primeFactors, q.factorization p = m.factorization p := by
        intro p hp; have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
        rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_of_ne hne7, zero_add]
      have hns7_all : ∀ p ∈ m.primeFactors, ¬ 7 ∣ sigPow p (m.factorization p) := by
        intro p hp h7p
        have hpp : sigma (p ^ m.factorization p) = sigPow p (m.factorization p) :=
          sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp) (m.factorization p)
        exact h7sig_not ((hpp.symm ▸ h7p).trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
      have hxs_tv : TailValid false true 17 xs := by
        apply tailValid_of_sorted
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          exact hp1_17.trans (hq_min_p1 p hp)
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
          refine ⟨Nat.prime_of_mem_primeFactors hp, hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)),
            fun h => by simp at h, fun _ => by rw [hq_fac_eq p hp]; exact hns7_all p hpm⟩
        · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
      have hxs_prod : listProd xs = q := by
        have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) = (L0.map (fun p => p ^ q.factorization p)).prod := by
          intro L0; induction L0 with | nil => simp [listProd] | cons p ps ih => simp [listProd, ih]
        rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
        exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
      have hxs_sig : listSig xs = sigma q := by rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
      have hsig_m : sigma m = sigPow 7 b * sigma q := by
        rw [hmq, sigma_mul_of_coprime hcop7q, sigma_prime_pow_eq (by decide : Nat.Prime 7)]
      have hmax_xs : 7 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
      have hab_xs : 2 * P3 * (7 ^ b * listProd xs) < SIG3 * (sigPow 7 b * listSig xs) := by
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq; simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
      have hexc_xs : SIG3 * (sigPow 7 b * listSig xs) = 2 * P3 * (7 ^ b * listProd xs) + excess := by
        have h1 : sigma n = 2 * n + excess := by omega
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at h1
        rw [hxs_prod, hxs_sig]; linarith
      have hchk : checkSeven false (checkBox 2 1 7 17) (7 ^ 1) (sigPow 7 1) 8 = true := by
        simpa [pow_one, sigPow_one] using ok2
      refine checkSeven_sound (fun h => by simp at h) hxs_len hxs_tv hmax_xs ?_ 8 1 (by decide) hb_pos hchk
      intro hbox_ok
      have hsig7_pos : 0 < sigPow 7 b :=
        lt_of_lt_of_le (pow_pos (by decide : 0 < 7) b)
          ((Nat.le_add_left (7 ^ b) (7 ^ (b - 1))).trans (sigPow_ge_two_terms (p := 7) (e := b) hb_pos))
      refine checkBox_sound (Or.inr (Or.inl rfl)) (by simpa [ModeExc] using hm2) 7 17 (7 ^ b) (sigPow 7 b) xs hbox_ok
        (pow_pos (by decide : 0 < 7) b) hsig7_pos ⟨8, rfl⟩ (by decide) hxs_len hxs_tv hmax_xs hab_xs hexc_xs ?_ ?_
      · intro d1 d2 hd1 hd2
        rw [hxs_prod, ← hmq] at hd1; rw [hxs_sig, ← hsig_m] at hd2
        set g := Nat.gcd d1 d2
        have hg_m : g ∣ m := (Nat.gcd_dvd_left d1 d2).trans hd1
        have hg_sm : g ∣ sigma m := (Nat.gcd_dvd_right d1 d2).trans hd2
        have hg_ex : g ∣ excess := Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right hg_sm _)
          (dvd_mul_of_dvd_right (hg_m.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩) 2)
        have hcop2 : Nat.Coprime g 2 := Nat.Coprime.symm ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr
          (fun h2 => by obtain ⟨t, ht⟩ := hm_odd.of_dvd_nat hg_m; omega))
        have hcop3 : Nat.Coprime g 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
          (fun h3 => hm_not3 (h3.trans hg_m)))
        have hcop6 : Nat.Coprime g 6 := hcop2.mul_right hcop3
        have hcop18 : Nat.Coprime g 18 := hcop6.mul_right hcop3
        have hcop54 : Nat.Coprime g 54 := hcop18.mul_right hcop3
        rcases hm2 with h | h | h <;> rw [h] at hg_ex
        · exact hcop6.dvd_of_dvd_mul_left (hg_ex : g ∣ 6 * 1)
        · exact hcop18.dvd_of_dvd_mul_left (hg_ex : g ∣ 18 * 1)
        · exact hcop54.dvd_of_dvd_mul_left (hg_ex : g ∣ 54 * 1)
      · intro pref suf hsplit hsuf
        obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
        have hprod_split : listProd pref * listProd suf = q := by rw [← listProd_append, ← hsplit, hxs_prod]
        have hpref_lt_q : listProd pref < q := by
          rw [← hprod_split]; exact lt_mul_of_one_lt_right (listProd_pos hpref_tv) (listProd_gt_one hsuf_tv hsuf)
        have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
        have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
        set d := 7 ^ b * listProd pref
        have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (7 ^ b) hpref_dvd_q
        have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
        have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) := sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr
          ⟨by rw [hnm]; exact Nat.mul_dvd_mul_left _ hd_dvd_m, by rw [hnm]; exact Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩))
        rw [sigma_mul_of_coprime (hcop3m.coprime_dvd_right hd_dvd_m), hsig3a_eq, h3a_eq,
          show d = 7 ^ b * listProd pref from rfl, sigma_mul_of_coprime (hcop7q.coprime_dvd_right hpref_dvd_q),
          sigma_prime_pow_eq (by decide : Nat.Prime 7), ← hpref_sig] at h3d_def
        simpa [d, mul_assoc] using h3d_def
    · -- MODE 3: p1 ∈ {19, 37, 43, 47}, excess = 42 => refute via ok3!
      exfalso
      have hp1_17 : 17 ≤ p1 := by rcases hp1_m3 with rfl | rfl | rfl | rfl <;> omega
      let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
      have hxs_eq_cons : xs = (p1, q.factorization p1) :: ([p2, p3, p4, p5, p6, p7].map (fun p => (p, q.factorization p))) := by
        dsimp [xs]; change L.map _ = _; rw [hL_eq]; rfl
      set ys := [p2, p3, p4, p5, p6, p7].map (fun p => (p, q.factorization p))
      have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
      have hys_len : ys.length = 6 := by simp [ys]
      have hxs_tv : TailValid false false 17 xs := by
        apply tailValid_of_sorted
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          exact hp1_17.trans (hq_min_p1 p hp)
        · intro x hx; simp only [xs, List.mem_map, Finset.mem_sort] at hx; obtain ⟨p, hp, rfl⟩ := hx
          refine ⟨Nat.prime_of_mem_primeFactors hp, hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)),
            fun h => by simp at h, fun h => by simp at h⟩
        · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
      have hxs_prod : listProd xs = q := by
        have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) = (L0.map (fun p => p ^ q.factorization p)).prod := by
          intro L0; induction L0 with | nil => simp [listProd] | cons p ps ih => simp [listProd, ih]
        rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
        exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
      have hxs_sig : listSig xs = sigma q := by rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
      have hsig_m : sigma m = sigPow 7 b * sigma q := by
        rw [hmq, sigma_mul_of_coprime hcop7q, sigma_prime_pow_eq (by decide : Nat.Prime 7)]
      have hmax_xs : 7 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
      have hab_xs : 2 * P3 * (7 ^ b * listProd xs) < SIG3 * (sigPow 7 b * listSig xs) := by
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq; simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
      have hexc_xs : SIG3 * (sigPow 7 b * listSig xs) = 2 * P3 * (7 ^ b * listProd xs) + 42 := by
        have h1 : sigma n = 2 * n + excess := by omega
        rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq, hm3] at h1
        rw [hxs_prod, hxs_sig]; linarith
      have hpref_all : ∀ pref suf, xs = pref ++ suf → suf ≠ [] →
          SIG3 * (sigPow 7 b * listSig pref) < 2 * P3 * (7 ^ b * listProd pref) := by
        intro pref suf hsplit hsuf
        obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
        have hprod_split : listProd pref * listProd suf = q := by rw [← listProd_append, ← hsplit, hxs_prod]
        have hpref_lt_q : listProd pref < q := by
          rw [← hprod_split]; exact lt_mul_of_one_lt_right (listProd_pos hpref_tv) (listProd_gt_one hsuf_tv hsuf)
        have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
        have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
        set d := 7 ^ b * listProd pref
        have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (7 ^ b) hpref_dvd_q
        have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
        have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) := sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr
          ⟨by rw [hnm]; exact Nat.mul_dvd_mul_left _ hd_dvd_m, by rw [hnm]; exact Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩))
        rw [sigma_mul_of_coprime (hcop3m.coprime_dvd_right hd_dvd_m), hsig3a_eq, h3a_eq,
          show d = 7 ^ b * listProd pref from rfl, sigma_mul_of_coprime (hcop7q.coprime_dvd_right hpref_dvd_q),
          sigma_prime_pow_eq (by decide : Nat.Prime 7), ← hpref_sig] at h3d_def
        simpa [d, mul_assoc] using h3d_def
      have hchk : checkSeven false (checkMode3P1 (checkBox 3 7 6)) (7 ^ 1) (sigPow 7 1) 8 = true := by
        simpa [pow_one, sigPow_one] using ok3
      refine checkSeven_sound (fun h => by simp at h) hxs_len hxs_tv hmax_xs ?_ 8 1 (by decide) hb_pos hchk
      intro hm3_ok
      have hp1_mem_list : p1 ∈ ([19, 37, 43, 47] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hp1_m3
      have hpow_ok : checkPow false false 7 p1 (7 ^ b) (sigPow 7 b) (p1 ^ 1) (sigPow p1 1) (checkBox 3 7 6 (p1 + 2)) 8 = true := by
        unfold checkMode3P1 at hm3_ok
        have h := List.all_eq_true.mp hm3_ok p1 hp1_mem_list
        simpa [pow_one, sigPow_one] using h
      rw [hxs_eq_cons] at hxs_tv hmax_xs hab_xs hexc_xs
      obtain ⟨_, _, hp1_odd, he1_pos', _, _, hys_tv⟩ := hxs_tv
      have hpref1 : SIG3 * (sigPow 7 b * sigPow p1 e1) < 2 * P3 * (7 ^ b * p1 ^ e1) := by
        have h := hpref_all [(p1, e1)] ys hxs_eq_cons (by simp [ys])
        simpa [listProd, listSig] using h
      have hmax_pow : 7 ^ b * p1 ^ e1 * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax_xs
      refine checkPow_sound hp1_pr.pos hp1_odd (by omega) (by omega : ys.length = 7 - 1) hys_tv
        (fun h => by simp at h) (fun h => by simp at h) hmax_pow hpref1 ?_ 8 1 (by decide) he1_pos' hpow_ok
      intro hbox_ok
      have hsig7_pos : 0 < sigPow 7 b :=
        lt_of_lt_of_le (pow_pos (by decide : 0 < 7) b)
          ((Nat.le_add_left (7 ^ b) (7 ^ (b - 1))).trans (sigPow_ge_two_terms (p := 7) (e := b) hb_pos))
      have hsigp1_pos : 0 < sigPow p1 e1 :=
        lt_of_lt_of_le (pow_pos hp1_pr.pos e1)
          ((Nat.le_add_left (p1 ^ e1) (p1 ^ (e1 - 1))).trans (sigPow_ge_two_terms (p := p1) (e := e1) he1_pos'))
      have hodd2 : Odd (p1 + 2) := by obtain ⟨t, rfl⟩ := hp1_odd; exact ⟨t + 1, by ring⟩
      have hab_ys : 2 * P3 * (7 ^ b * p1 ^ e1 * listProd ys) < SIG3 * (sigPow 7 b * sigPow p1 e1 * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab_xs
      have hexc_ys : SIG3 * (sigPow 7 b * sigPow p1 e1 * listSig ys) = 2 * P3 * (7 ^ b * p1 ^ e1 * listProd ys) + 42 := by
        simpa [listProd, listSig, mul_assoc] using hexc_xs
      refine checkBox_sound (Or.inr (Or.inr rfl)) (by simp [ModeExc]) 6 (p1 + 2)
        (7 ^ b * p1 ^ e1) (sigPow 7 b * sigPow p1 e1) ys hbox_ok
        (Nat.mul_pos (pow_pos (by decide : 0 < 7) b) (pow_pos hp1_pr.pos e1))
        (Nat.mul_pos hsig7_pos hsigp1_pos) hodd2 (by omega) hys_len hys_tv hmax_pow hab_ys hexc_ys ?_ ?_
      · intro d1 d2 hd1 hd2
        have hd1' : d1 ∣ m := by
          have : 7 ^ b * p1 ^ e1 * listProd ys = m := by
            rw [hmq, ← hxs_prod, hxs_eq_cons]; simp [e1, listProd, mul_assoc]
          rwa [this] at hd1
        have hd2' : d2 ∣ sigma m := by
          have : sigPow 7 b * sigPow p1 e1 * listSig ys = sigma m := by
            rw [hsig_m, ← hxs_sig, hxs_eq_cons]; simp [e1, listSig, mul_assoc]
          rwa [this] at hd2
        set g := Nat.gcd d1 d2
        have hg_m : g ∣ m := (Nat.gcd_dvd_left d1 d2).trans hd1'
        have hg_sm : g ∣ sigma m := (Nat.gcd_dvd_right d1 d2).trans hd2'
        have hg_ex : g ∣ 42 := by
          rw [← hm3]
          exact Nat.dvd_sub (by rw [hsig_n]; exact dvd_mul_of_dvd_right hg_sm _)
            (dvd_mul_of_dvd_right (hg_m.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩) 2)
        have hcop2 : Nat.Coprime g 2 := Nat.Coprime.symm ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr
          (fun h2 => by obtain ⟨t, ht⟩ := hm_odd.of_dvd_nat hg_m; omega))
        have hcop3 : Nat.Coprime g 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
          (fun h3 => hm_not3 (h3.trans hg_m)))
        exact (hcop2.mul_right hcop3).dvd_of_dvd_mul_left (hg_ex : g ∣ 6 * 7)
      · intro pref suf hsplit hsuf
        have h := hpref_all ((p1, e1) :: pref) suf (by rw [hxs_eq_cons, hsplit]; rfl) hsuf
        simpa [listProd, listSig, mul_assoc] using h
    · exact hpp

end OMA.E470C9N5P7A14

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.E470C9N5P7A14.main_proof
