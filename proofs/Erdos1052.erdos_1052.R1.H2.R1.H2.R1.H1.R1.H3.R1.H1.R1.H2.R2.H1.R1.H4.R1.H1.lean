import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1

/-!
# Complete proof closing `H4.R1.H1` (mixed three-member support with `w` supplying `7933`)

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK),
completely closing hypothesis `H1` of our merged reduction `#70834` (`H4.R1`) with `A = 64`:

1. **Uniform Fermat-seed lower bound `65537 ≤ z0`**:
   - When `a % 32 = 16`, `65537 ∈ S` forces `z0 = 65537` by uniqueness of the `2 mod 3` member
     in `S = {3967, z0, w}`.
   - When `64 ∣ a`, splitting on `v_2(a)` handles `F_6, F_7, F_8` by finite congruence sieves
     mod `384, 768, 1536`, `F_9` via `2424833 ∣ 2^512 + 1`, `F_10` via `45592577 ∣ 2^1024 + 1`,
     `a % 4096 ≠ 2048` and `a % 8192 ≠ 4096` by hypothesis, and `8192 ∣ a` via `16384 ∣ z0 - 1`.
2. **Forest-packing elimination of composite `2*w - 1` and `w ≥ 38700`**:
   - With `64 < a` and `65537 ≤ z0`, the refined forest-packing bound from `H4.R1` forces
     `(2 * w - 1).Prime` and `16000 ≤ w ≤ 38699`.
3. **Order-and-chain elimination of all `216` surviving primes `w ∈ [16000, 38699]`**:
   - Trial division by primes `5..281` (`281^2 > 77397 ≥ 2*w - 1`) isolates all `284` prime pairs
     `(w, 2*w - 1)` in `[16000, 38699]` with zero pseudoprimes.
   - From `7933 ∣ 1 + w^(v w)` and `¬ 4 ∣ v w`, either `v w` is odd (`w^1983 ≡ -1 mod 7933`,
     `w + 1 ∣ 1 + w^(v w)`) or `v w ≡ 2 mod 4` (`w^3966 ≡ -1 mod 7933`, `w^2 + 1 ∣ 1 + w^(v w)`).
   - Every one of the `216` surviving primes `w` dies in at most `3` prime-factor steps (`w+1` or
     `w^2+1` -> `q+1` -> a forbidden prime `< 152`, `433/991/1213/1783`, duplicate supplier of
     `3, 5, 7, 19, 7933, 8191`, or a `2 mod 3` prime outside `S`), certified via a verified
     Pratt-Lucas prime table.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H4.R1
-- Credit: @KevinBigham

namespace Erdos1052H4R1H1Proof

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, b, e =>
    let t := mpow m k (b * b % m) (e / 2)
    if e % 2 == 0 then t else b * t % m

private lemma mpow_cast {m : ℕ} (k b e : ℕ) (bound : e < 2 ^ k) :
    ((mpow m k b e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with heven
    · have h0 : e % 2 = 0 := beq_iff_eq.mp heven
      rw [ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
      congr 1
      omega
    · have h1 : e % 2 ≠ 0 := by intro h; exact heven (beq_iff_eq.mpr h)
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul,
          ← pow_two, ← pow_mul, ← pow_succ']
      congr 1
      omega

private lemma mpow_lt {m : ℕ} (hm : 1 < m) (k b e : ℕ) : mpow m k b e < m := by
  induction k generalizing b e with
  | zero => exact hm
  | succ k ih =>
    simp only [mpow]
    split_ifs
    · exact ih _ _
    · exact Nat.mod_lt _ (by omega)

/- ### 1. Pre-proved primes and elementary arithmetic helpers -/

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_607 : Nat.Prime 607 := by norm_num
private lemma prime_3967 : Nat.Prime 3967 := by norm_num
private lemma prime_7933 : Nat.Prime 7933 := by norm_num
private lemma prime_8191 : Nat.Prime 8191 := by norm_num
private lemma prime_19423 : Nat.Prime 19423 := by norm_num
private lemma prime_63487 : Nat.Prime 63487 := by norm_num
private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_63463 : Nat.Prime 63463 := by norm_num
private lemma prime_131071 : Nat.Prime 131071 := by norm_num
private lemma prime_155383 : Nat.Prime 155383 := by norm_num

private lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

private lemma nat_cases_2 (t : ℕ) : t = 0 ∨ 1 ≤ t := by omega
private lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
private lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
private lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
private lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
private lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
private lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
private lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

private lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h0 : ¬ 3 ∣ p) (h1 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  omega

private lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

private lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM

private lemma pow9_wt_bound {w : ℚ} (hw : 100 ≤ w) :
    ((3 * w) / (3 * w - 4)) ^ 9 ≤ ((w + 1) / (w - 5)) ^ 2 := by
  have h1 : (0 : ℚ) < 3 * w - 4 := by linarith
  have h2 : (0 : ℚ) < w - 5 := by linarith
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  set t : ℚ := w - 100
  have ht : 0 ≤ t := by linarith
  have hw' : w = t + 100 := by linarith
  rw [hw']
  have hdiff : ((t + 100) + 1) ^ 2 * (3 * (t + 100) - 4) ^ 9 -
      (3 * (t + 100)) ^ 9 * ((t + 100) - 5) ^ 2 =
      298696480110911776096256 + 27043713690397249961984 * t +
      1088202733501816438784 * t ^ 2 + 25542296183093280768 * t ^ 3 +
      385402431991044096 * t ^ 4 + 3876749063566848 * t ^ 5 +
      25996789824768 * t ^ 6 + 112066638912 * t ^ 7 +
      281799324 * t ^ 8 + 314928 * t ^ 9 := by ring
  have hpos : (0 : ℚ) ≤ 298696480110911776096256 + 27043713690397249961984 * t +
      1088202733501816438784 * t ^ 2 + 25542296183093280768 * t ^ 3 +
      385402431991044096 * t ^ 4 + 3876749063566848 * t ^ 5 +
      25996789824768 * t ^ 6 + 112066638912 * t ^ 7 +
      281799324 * t ^ 8 + 314928 * t ^ 9 := by positivity
  linarith

private lemma pow5_wt_bound {w : ℚ} (hw : 100 ≤ w) :
    ((3 * w) / (3 * w - 4)) ^ 5 ≤ (w + 1) / (w - 6) := by
  have h1 : (0 : ℚ) < 3 * w - 4 := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  set t : ℚ := w - 100
  have ht : 0 ≤ t := by linarith
  have hw' : w = t + 100 := by linarith
  rw [hw']
  have hdiff : ((t + 100) + 1) * (3 * (t + 100) - 4) ^ 5 -
      (3 * (t + 100)) ^ 5 * ((t + 100) - 6) =
      1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by ring
  have hpos : (0 : ℚ) ≤ 1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by positivity
  linarith

private lemma le_of_pow_le_pow_rat {a b : ℚ} {k : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hgt : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith


private lemma prime_16381 : Nat.Prime 16381 := by norm_num
private lemma prime_524287 : Nat.Prime 524287 := by norm_num
private lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

private lemma chunkA_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
      ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) ≤ (100007378 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)) ≤
      (100006246 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_m_both :
    ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
        (3221225472 / 3221225468 : ℚ)) ≤ (100001100 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_2 :
    (100006246 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007348 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_3 :
    ((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000900 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_base :
    (100007378 / 100000000 : ℚ) * (100007348 / 100000000 : ℚ) *
      (100000900 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) * (1 : ℚ) ≤
      (100005820 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)) ≤
      (100006420 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_2 :
    (100006420 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007521 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_3 :
    ((126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000915 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_base :
    (100005820 / 100000000 : ℚ) * (100007521 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_base_hi :
    (100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ) ≤ (100015685 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) *
      ((63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)) ≤ (100007440 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_2a :
    (1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ) ≤ (100000880 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_2 :
    (100000880 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100001981 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_4 :
    (100008722 / 100000000 : ℚ) * (100000100 / 100000000 : ℚ) ≤ (100008825 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_grand :
    (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) * (100008825 / 100000000 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_card2_contra :
    (100015685 / 100000000 : ℚ) * ((3 * 344321 : ℚ) / (3 * 344321 - 2)) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_card4_contra :
    (100015685 / 100000000 : ℚ) * (100002805 / 100000000 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_two2_contra :
    (100015685 / 100000000 : ℚ) * (1 + (4162081 / 4160448 - 1) / 9 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_miss_contra :
    (100015685 / 100000000 : ℚ) * (1197885666203 / 1197834583680 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_bigw_contra :
    (100015685 / 100000000 : ℚ) *
      (((3 * 31238 : ℚ) / (3 * 31238 - 4)) * ((3 * 344321 : ℚ) / (3 * 344321 - 2))) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

/- ### 2. Factor-2 and factor-4 telescoping bounds and elementary `∏ (1 + x)` inequality -/

private lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

private lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

private lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

private lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

private lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

private lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

private lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

private lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

private lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

private lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

private lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

private lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

private lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity

private lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


private lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 3 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  let key : ℕ → ℕ := fun s => ordCompl[2] (s + 1)
  let K : Finset ℕ := F.image key
  have hfib : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hK_info : ∀ M ∈ K, 3967 * 3967 ≤ M ∧ 0 < M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨s, hs, rfl⟩
    have hsI := hF s hs
    have hpos : 0 < key s := Nat.ordCompl_pos 2 (by omega)
    have hne1 : key s ≠ 1 := hsI.2.2.2.1
    have hnew : ∀ w ∈ S, key s ≠ w := hsI.2.2.2.2
    have hdivS : ∀ r : ℕ, r.Prime → r ∣ key s → r ∈ S := by
      intro r hrp hrdvd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrdvd
      exact hsI.2.2.1 r hrp hr2 (hrdvd.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨r₁, hr₁p, hr₁d⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨m, hm⟩ := hr₁d
    have hr₁S : r₁ ∈ S := hdivS r₁ hr₁p ⟨m, hm⟩
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1, mul_one] at hm
      exact hnew r₁ hr₁S hm
    obtain ⟨r₂, hr₂p, hr₂m⟩ := Nat.exists_prime_and_dvd hm1
    have hr₂S : r₂ ∈ S := hdivS r₂ hr₂p (hr₂m.trans ⟨r₁, by rw [mul_comm]; exact hm⟩)
    have hr₁ge : 3967 ≤ r₁ := (hS_prime r₁ hr₁S).2
    have hr₂ge : 3967 ≤ r₂ := (hS_prime r₂ hr₂S).2
    have hm_ge : r₂ ≤ m := Nat.le_of_dvd (by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      linarith only [hm, hpos]) hr₂m
    have hbig : 3967 * 3967 ≤ key s := by
      rw [hm]
      exact Nat.mul_le_mul hr₁ge (le_trans hr₂ge hm_ge)
    exact ⟨hbig, hpos, hne1, hnew, hdivS⟩
  have hstep1 : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hF s (Finset.mem_filter.mp hs).1).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hMI := hK_info M hM
      have hqr : ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound (by omega) (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          dsimp only [key] at hks
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hstep1.trans ?_
  let N := K.sup (fun M => S.sup (fun w => M.factorization w)) + 2
  let K' := K ∪ insert 1 S
  have hdisj : Disjoint K (insert 1 S) := by
    rw [Finset.disjoint_left]
    intro M hMK hM1S
    have hMI := hK_info M hMK
    rcases Finset.mem_insert.mp hM1S with rfl | hMS
    · exact hMI.2.2.1 rfl
    · exact hMI.2.2.2.1 M hMS rfl
  have h1notS : (1 : ℕ) ∉ S := fun h1 => (hS_prime 1 h1).1.ne_one rfl
  have hK'_sum : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
    refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) N K' ?_
    intro M hM
    rcases Finset.mem_union.mp hM with hMK | hM1S
    · have hMI := hK_info M hMK
      refine ⟨hMI.2.1, hMI.2.2.2.2, fun w hw => ?_⟩
      have h1 : M.factorization w ≤ S.sup (fun u => M.factorization u) := Finset.le_sup hw
      have h2 : S.sup (fun u => M.factorization u) ≤ K.sup (fun x => S.sup (fun u => x.factorization u)) :=
        Finset.le_sup (f := fun x => S.sup (fun u => x.factorization u)) hMK
      omega
    · rcases Finset.mem_insert.mp hM1S with rfl | hMS
      · refine ⟨by norm_num, fun r hrp hrdvd => (hrp.not_dvd_one hrdvd).elim, fun w _ => ?_⟩
        simp; omega
      · have hMp := (hS_prime M hMS).1
        refine ⟨hMp.pos, fun r hrp hrdvd => ?_, fun w hw => ?_⟩
        · rw [(Nat.prime_dvd_prime_iff_eq hrp hMp).mp hrdvd]; exact hMS
        · by_cases hwM : w = M
          · rw [hwM, hMp.factorization_self]; omega
          · rw [hMp.factorization, Finsupp.single_eq_of_ne hwM]; omega
  have hsum_split : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) =
      (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) + 1 + ∑ w ∈ S, (1 : ℚ) / (w : ℚ) := by
    dsimp only [K']
    rw [Finset.sum_union hdisj, Finset.sum_insert h1notS]
    simp; ring
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = (3967 / 3966 : ℚ) := by norm_num
      rw [h3967v]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
      dsimp only [b]
      field_simp [show (w : ℚ) - 1 ≠ 0 by linarith]
      ring
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 3 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB

private lemma higher_S_bound_15292 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000050 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 15292) (eps := 15 / 10 ^ 8) (B := 100000050 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

private lemma higher_S_bound_7756 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000100 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 7756) (eps := 30 / 10 ^ 8) (B := 100000100 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

/- ### 5. `S`-weight lower bounds and single-`S` product bound -/

private lemma S_other_ge_7756 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 7756 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwne)] at this
  have h3967_le : (3968 / 3963 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 4) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 4 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3963 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ (2101 / 2097 : ℚ) / (3968 / 3963 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3963)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 4)] at hw_div
  norm_num at hw_div
  have hwq : (7755 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

private lemma S_other_ge_15292 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard3 : 3 ≤ S.card)
    (hcard4 : S.card ≤ 4) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 15292 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have h3967_le : (3968 / 3962 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 5) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 5 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3962 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 5)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 5)] at hw_div
  norm_num at hw_div
  have hwq : (15291 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

private lemma single_S_product_bound {S : Finset ℕ} (h3967 : 3967 ∈ S)
    (hcard2 : 2 ≤ S.card) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hz2 : ∃ z ∈ S, z % 3 = 2) :
    ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (100008722 / 100000000 : ℚ) := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 hcard4 hadm hwt hw
  have hsplit_wt : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    have h1 := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967
    have h3967cast : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) =
        ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by norm_num
    rw [h3967cast] at h1
    rwa [h1]
  have hterm_le : ∀ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) := by
    intro w hw
    have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
    split_ifs
    · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · exact le_rfl
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with hc | hc | hc
  · obtain ⟨z, hzS, hzmod⟩ := hz2
    have hzne : z ≠ 3967 := by rintro rfl; norm_num at hzmod
    have hzE : z ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hzne, hzS⟩
    have hcardE : (S.erase 3967).card = 1 := by rw [Finset.card_erase_of_mem h3967, hc]
    have hEq : S.erase 3967 = {z} := by
      have hsub : ({z} : Finset ℕ) ⊆ S.erase 3967 := Finset.singleton_subset_iff.mpr hzE
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardE]; simp)).symm
    rw [hEq, Finset.prod_singleton, if_pos hzmod]
    have hz7756 : (7756 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hother z hzE
    have h1 : (3 * (z : ℚ)) / (3 * (z : ℚ) - 2) ≤ (3 * 7756 : ℚ) / (3 * 7756 - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    refine h1.trans ?_
    norm_num
  · have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) ≤
        (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) := by
      rw [hc] at hsplit_wt
      have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((3 : ℕ) : ℚ)) = 3968 / 3962 := by norm_num
      have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((3 : ℕ) : ℚ))) =
          ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) := by
        refine Finset.prod_congr rfl fun w _ => by norm_num; ring
      rw [h3967v, hcongr] at hsplit_wt
      exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hsplit_wt
    have hstep1 : ∏ w ∈ S.erase 3967,
        (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
         else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
        ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) hterm_le
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    refine hstep1.trans ?_
    have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity)
    refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 9) ?_
    rw [← Finset.prod_pow]
    have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 9 ≤
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) ^ 2 := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
      · exact pow9_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
    have hnnW : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < (w : ℚ) - 5 := by linarith
        positivity)
    have hsq : (∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5))) ^ 2 ≤
        ((2101 / 2097 : ℚ) / (3968 / 3962 : ℚ)) ^ 2 :=
      pow_le_pow_left₀ hnnW hrem_wt 2
    rw [← Finset.prod_pow] at hsq
    refine (hpow_le.trans hsq).trans ?_
    norm_num
  · have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) ≤
        (2101 / 2097 : ℚ) / (3968 / 3961 : ℚ) := by
      rw [hc] at hsplit_wt
      have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((4 : ℕ) : ℚ)) = 3968 / 3961 := by norm_num
      have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((4 : ℕ) : ℚ))) =
          ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
        refine Finset.prod_congr rfl fun w _ => by norm_num; ring
      rw [h3967v, hcongr] at hsplit_wt
      exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3961)).mpr hsplit_wt
    have hstep1 : ∏ w ∈ S.erase 3967,
        (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
         else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
        ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) hterm_le
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    refine hstep1.trans ?_
    have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity)
    refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 5) ?_
    rw [← Finset.prod_pow]
    have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 5 ≤
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
      · exact pow5_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
    refine (hpow_le.trans hrem_wt).trans ?_
    norm_num


private lemma single_S_card4_bound {S : Finset ℕ} (h3967 : 3967 ∈ S)
    (hcard4 : S.card = 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (100002805 / 100000000 : ℚ) := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 (le_of_eq hcard4) hadm hwt hw
  have hsplit_wt : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    have h1 := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967
    have h3967cast : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) =
        ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by norm_num
    rw [h3967cast] at h1
    rwa [h1]
  have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) ≤
      (2101 / 2097 : ℚ) / (3968 / 3961 : ℚ) := by
    rw [hcard4] at hsplit_wt
    have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((4 : ℕ) : ℚ)) = 3968 / 3961 := by norm_num
    have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((4 : ℕ) : ℚ))) =
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
      refine Finset.prod_congr rfl fun w _ => by norm_num; ring
    rw [h3967v, hcongr] at hsplit_wt
    exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3961)).mpr hsplit_wt
  have hstep1 : ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
      ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      · exact le_rfl
  refine hstep1.trans ?_
  have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
    Finset.prod_nonneg (fun w hw => by
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity)
  refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 5) ?_
  rw [← Finset.prod_pow]
  have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 5 ≤
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity
    · exact pow5_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
  refine (hpow_le.trans hrem_wt).trans ?_
  norm_num

/- ### 6. Arithmetic helpers and refined child/start lower bounds -/

private lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

private lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

private lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

private lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩

private lemma child_cases_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 155383 ∨ 1204225 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 19423 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 19423) hr31
    linarith only [h2qr, hm]


private lemma child_lb_16381 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 1015621 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 16381 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr31
    linarith only [h2qr, hm]

private lemma child_lb_16381_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 7305925 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 16381 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr223
    linarith only [h2qr, hm]

private lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 9633745 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 155383 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr31
    linarith only [h2qr, hm]

private lemma child_lb_155383_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 155383 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr223
    linarith only [h2qr, hm]

private lemma child_lb_63487 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3936193 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63487 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr31
    linarith only [h2qr, hm]

private lemma child_lb_63487_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28315201 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1625267) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 63487 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr223
    linarith only [h2qr, hm]

private lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 7870465 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr31
    linarith only [h2qr, hm]

private lemma child_lb_126943_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr223
    linarith only [h2qr, hm]

private lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 131071 h32
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 131071) hr31
    linarith only [h2qr, hm]

private lemma child_cases_524287 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 524287 ∣ c + 1) (hsqf : ¬ 524287 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 1048573 ∨ 16777183 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 524287
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 838859) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 524287 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_524287 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_524287 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 524287) hr31
    linarith only [h2qr, hm]

private lemma child_lb_1048573 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1048573 ∣ c + 1) (hsqf : ¬ 1048573 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 65011525 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1048573
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 1048573 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_1048573 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_1048573 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 1048573) hr31
    linarith only [h2qr, hm]

private def capFn (no31 : Bool) (s : ℕ) : ℚ :=
  if s = 16381 then
    if no31 then (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)
    else (16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)
  else if s = 19423 then
    if no31 then (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)
    else (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)
  else if s = 63487 then
    if no31 then (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)
    else (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)
  else if s = 126943 then
    if no31 then (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)
    else (126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)
  else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
  else if s = 524287 then (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

private lemma capFn_ge_one (no31 : Bool) {s : ℕ} (hs3 : 3 ≤ s) : (1 : ℚ) ≤ capFn no31 s := by
  dsimp only [capFn]
  split_ifs <;> try norm_num
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
  rw [one_le_div (by linarith)]; linarith

private lemma capFn_eq_std (no31 : Bool) {s : ℕ}
    (h0 : s ≠ 16381) (h1 : s ≠ 19423) (h2 : s ≠ 63487) (h3 : s ≠ 126943)
    (h4 : s ≠ 131071) (h5 : s ≠ 524287) : capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  simp [capFn, h0, h1, h2, h3, h4, h5]

private lemma capFn_le_of_ge (no31 : Bool) {s B : ℕ} (hB : 524288 ≤ B) (hsB : B ≤ s) :
    capFn no31 s ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) := by
  rw [capFn_eq_std no31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hBq : (524288 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have hsq : (B : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma start_607_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 31 ≤ r) :
    capFn no31 s ≤ capFn no31 19423 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h19 : s = 19423
  · rw [h19]
  · have h37633 : 37633 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 607
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; exact (h19 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
            calc 512 = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
          have hm := Nat.mul_le_mul_right 607 h512
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
        have hr31 := hodd_ge31 r hrp hr2 hrdvd
        have hm := Nat.mul_le_mul_left (2 * 607) hr31
        linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    by_cases h63 : s = 63487
    · rw [h63]; cases no31 <;> (simp [capFn]; norm_num)
    · by_cases h126 : s = 126943
      · rw [h126]; cases no31 <;> (simp [capFn]; norm_num)
      · by_cases h131 : s = 131071
        · rw [h131]; cases no31 <;> (simp [capFn]; norm_num)
        · by_cases h524 : s = 524287
          · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
          · rw [capFn_eq_std no31 hne16 h19 h63 h126 h131 h524]
            have hsq : (37633 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h37633
            have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (37634 / 37632 : ℚ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
            cases no31
            · have hcap19 : capFn false 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)
            · have hcap19 : capFn true 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)

private lemma start_31_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 31 ∣ s + 1) (hsqf : ¬ 31 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (_hno607 : ¬ 607 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 31 ∨ r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ capFn no31 63487 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h63 : s = 63487
  · rw [h63]
  · have h245 : 245953 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 31
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht
          exact (not_prime_of_mul (a := 59) (b := 269) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h63 (by linarith only [ht])).elim
        · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
            calc 8192 = 2 ^ 13 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
          have hm := Nat.mul_le_mul_right 31 h8192
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hr31, hrdvd⟩ := exists_other_odd_prime prime_31 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_31 (by norm_num) hrp hr2 hr31 hdvd hrdvd
        rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr3967
        · exact (hr31 rfl).elim
        · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3
              prime_31 (by norm_num) (by norm_num) prime_223 (by norm_num) (by norm_num)
              (by norm_num : (223 : ℕ) ≠ 31) hdvd hrdvd hsqf hsqf223 with
            ⟨t, ht⟩ | ⟨w, hwp, hw2, hw31, hw223, hwdvd, hwle⟩
          · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 2765) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 29) (b := 1907) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 44243) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
                calc 128 = 2 ^ 7 := by norm_num
                  _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
              have hm := Nat.mul_le_mul_right (31 * 223) h128
              linarith only [ht, hm]
          · have hw3967 : 3967 ≤ w := by
              rcases hdiv w hwp hw2 hwdvd with rfl | rfl | hge
              · exact (hw31 rfl).elim
              · exact (hw223 rfl).elim
              · exact hge
            have hm := Nat.mul_le_mul_left (2 * 31 * 223) hw3967
            linarith only [hwle, hm]
        · have hm := Nat.mul_le_mul_left (2 * 31) hr3967
          linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hne19 : s ≠ 19423 := by omega
    have hne126 : s ≠ 126943 := by omega
    have hne131 : s ≠ 131071 := by omega
    by_cases h524 : s = 524287
    · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
    · rw [capFn_eq_std no31 hne16 hne19 h63 hne126 hne131 h524]
      have hsq : (245953 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h245
      have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
      cases no31
      · have hcap63 : capFn false 63487 = (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)
      · have hcap63 : capFn true 63487 = (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)

private lemma start_223_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  have h1769 : 1769281 ≤ s := by
    by_cases hoc : ordCompl[2] (s + 1) = 223
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
        have hm := Nat.mul_le_mul_right 223 h8192
        linarith only [ht, hm]
    · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
      have h2qr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      rcases hdiv r hrp hr2 hrdvd with rfl | hr3967
      · exact (hr223 rfl).elim
      · have hm := Nat.mul_le_mul_left (2 * 223) hr3967
        linarith only [h2qr, hm]
  exact (capFn_le_of_ge no31 (by norm_num : 524288 ≤ 1769281) h1769).trans_eq (by norm_num)

private lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

private lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring

/- ### 7. Unitary-perfect balance and supplier lemmas -/

private lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

private lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

private lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩

private lemma prod_singleton_cap_le (no31 : Bool) {F : Finset ℕ} {x : ℕ} {B : ℚ}
    (h1 : 1 ≤ B) (hF : ∀ s ∈ F, s = x ∧ capFn no31 s ≤ B) :
    ∏ s ∈ F, capFn no31 s ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using h1
  · have hEq : F = {x} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs; exact (hF s hs).1
      · rintro rfl; rw [← (hF y hy).1]; exact hy
    rw [hEq, Finset.prod_singleton]
    exact (hF x (hEq ▸ Finset.mem_singleton_self x)).2

private lemma denom_bound {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha64 : 64 ≤ a) (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000012 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hw_bound : ∀ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ 1 + 1 / (w : ℚ) ^ 2 := by
    intro w hw
    have hwpos : (1 : ℚ) ≤ (w : ℚ) := by
      by_cases h : w = 3967
      · rw [h]; norm_num
      · exact_mod_cast le_trans (by norm_num) (hother w (Finset.mem_erase.mpr ⟨h, hw⟩))
    have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ hwpos (hv2 w hw)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (w : ℚ) ^ 2) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 2 := by
    simpa using hw_bound 3967 h3967
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (7756 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · refine (hw_bound w (Finset.mem_erase.mp hw).2).trans ?_
        have hwq : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hsq : (7756 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (7756 : ℚ) ^ 2) hsq
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967
      omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hnn_rest : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hnn_rest (by norm_num)
  have hnn_S : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) hnn_rest
  have hmul := mul_le_mul h2le hS_le hnn_S (by positivity)
  refine hmul.trans ?_
  have h2_64 : 1 + 1 / (2 : ℚ) ^ 64 ≤ 1000000001 / 1000000000 := by
    have : (10 ^ 12 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 12) this
    linarith
  have h3967_num : 1 + 1 / (3967 : ℚ) ^ 2 ≤ 1000000064 / 1000000000 := by norm_num
  have h7756_one : 1 + 1 / (7756 : ℚ) ^ 2 ≤ 1000000017 / 1000000000 := by norm_num
  have h7756_num : (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤ (1000000017 / 1000000000 : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h7756_one 3
  have hS_num : (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤
      (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 :=
    mul_le_mul h3967_num h7756_num (by positivity) (by norm_num)
  have hS_num2 : (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 ≤
      1000000116 / 1000000000 := by norm_num
  have hmul2 := mul_le_mul h2_64 (hS_num.trans hS_num2) (by positivity) (by norm_num)
  refine hmul2.trans ?_
  norm_num


/- ### 8. Parameterized forest-starts packing engine for `H4.R1` -/

private lemma forest_cap_bound (no31 : Bool) {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_uniq : ∀ q ∈ P, ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), capFn no31 s := by
  classical
  refine forest_prod_le_refined
    (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
    hP_uniq
    (fun s hs => capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s hs).2.1)) ?_
  intro L hL hmemL hstepL
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP : x ∈ P := hmemL x (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  by_cases h0 : x = 16381
  · cases no31 with
    | true =>
      have href := chain_prod_le_refined hL (c_lb := 7305925) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
        exact child_lb_16381_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((7305925 : ℚ) + 1) / ((7305925 : ℚ) - 1)) = capFn true x
      rw [h0]; simp [capFn]; norm_num
    | false =>
      have href := chain_prod_le_refined hL (c_lb := 1015621) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        exact child_lb_16381 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((1015621 : ℚ) + 1) / ((1015621 : ℚ) - 1)) = capFn false x
      rw [h0]; simp [capFn]; norm_num
  · by_cases h1 : x = 19423
    · cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha19 : a = 19423 := by simpa [x] using h1
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha19]
          cases no31 <;> (rw [h1]; simp [capFn]; norm_num)
        | cons y rest' =>
          have hyP : y ∈ P := hmemL y (by simp)
          have hyI := hP_prop y hyP
          have h19dvd : 19423 ∣ y + 1 := by
            have := (hstepL 0 (by simp)).1
            simpa [ha19] using this
          have h19sqf : ¬ 19423 ^ 2 ∣ y + 1 := hP_sqf 19423 (h1 ▸ hxP) y hyP
          have hcases := child_cases_19423 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h19dvd h19sqf (hP_odd31 y hyP)
          set R := y :: rest'
          have hRne : R ≠ [] := List.cons_ne_nil _ _
          have ha_not_R : a ∉ R.toFinset := by
            intro haR
            have haR' : a ∈ R := List.mem_toFinset.mp haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
            have hj' : j + 1 < (a :: y :: rest').length := by
              dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha19]
          have hcast19 : (((19423 : ℕ) : ℚ) + 1) / ((19423 : ℕ) : ℚ) = (19424 / 19423 : ℚ) := by norm_num
          cases no31 with
          | true =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 69300817) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    have h223 := hP_no31_child rfl _ hzP ⟨y, hyP, by simpa [R] using (hstepL 1 hlen2).1⟩
                    exact child_lb_155383_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq h223)
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn true x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
          | false =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 9633745) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    exact child_lb_155383 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn false x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    · by_cases h2 : x = 63487
      · cases no31 with
        | true =>
          have href := chain_prod_le_refined hL (c_lb := 28315201) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
            exact child_lb_63487_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((28315201 : ℚ) + 1) / ((28315201 : ℚ) - 1)) = capFn true x
          rw [h2]; simp [capFn]; norm_num
        | false =>
          have href := chain_prod_le_refined hL (c_lb := 3936193) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            exact child_lb_63487 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((3936193 : ℚ) + 1) / ((3936193 : ℚ) - 1)) = capFn false x
          rw [h2]; simp [capFn]; norm_num
      · by_cases h3 : x = 126943
        · cases no31 with
          | true =>
            have href := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
              exact child_lb_126943_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((16248703 : ℚ) + 1) / ((16248703 : ℚ) - 1)) = capFn true x
            rw [h3]; simp [capFn]; norm_num
          | false =>
            have href := chain_prod_le_refined hL (c_lb := 7870465) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              exact child_lb_126943 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((7870465 : ℚ) + 1) / ((7870465 : ℚ) - 1)) = capFn false x
            rw [h3]; simp [capFn]; norm_num
        · by_cases h4 : x = 131071
          · have href := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 131071 ∣ L[1]'hlen + 1 := h4 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 131071 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 131071 (h4 ▸ hxP) _ hcP
              exact child_lb_131071 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((4194271 : ℚ) + 1) / ((4194271 : ℚ) - 1)) = capFn no31 x
            rw [h4]; simp [capFn]; norm_num
          · by_cases h5 : x = 524287
            · cases L with
              | nil => exact (hL rfl).elim
              | cons a rest =>
                have ha524 : a = 524287 := by simpa [x] using h5
                cases rest with
                | nil =>
                  simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
                    Finset.prod_empty, mul_one, ha524]
                  rw [h5]; simp [capFn]; norm_num
                | cons y rest' =>
                  have hyP : y ∈ P := hmemL y (by simp)
                  have hyI := hP_prop y hyP
                  have h524dvd : 524287 ∣ y + 1 := by
                    have := (hstepL 0 (by simp)).1
                    simpa [ha524] using this
                  have h524sqf : ¬ 524287 ^ 2 ∣ y + 1 := hP_sqf 524287 (h5 ▸ hxP) y hyP
                  have hcases := child_cases_524287 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h524dvd h524sqf (hP_odd31 y hyP)
                  set R := y :: rest'
                  have hRne : R ≠ [] := List.cons_ne_nil _ _
                  have ha_not_R : a ∉ R.toFinset := by
                    intro haR
                    have haR' : a ∈ R := List.mem_toFinset.mp haR
                    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
                    have hj' : j + 1 < (a :: y :: rest').length := by
                      dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
                    have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
                    exact ne_of_lt hlt hj_eq.symm
                  rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha524]
                  have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                      (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rcases hcases with hy104 | hy167
                    · have href := chain_prod_le_refined (L := R) hRne (c_lb := 65011525) (by norm_num)
                        (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                        (fun hlen => by
                          have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                          have hzP := hmemL _ (List.getElem_mem hlen2)
                          have hzI := hP_prop _ hzP
                          have hd : 1048573 ∣ R[1]'hlen + 1 := by
                            have := (hstepL 1 hlen2).1
                            simpa [R, hy104] using this
                          have hsq : ¬ 1048573 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 1048573 (hy104 ▸ hyP) _ hzP
                          exact child_lb_1048573 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                      refine href.trans_eq ?_
                      simp only [R, List.getElem_cons_zero, hy104]; norm_num
                    · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                      simp only [R, List.getElem_cons_zero] at hcp
                      have hyq : (16777183 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy167
                      have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (16777184 / 16777182 : ℚ) := by
                        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                      exact (hcp.trans h1').trans (by norm_num)
                  have hcap524 : capFn no31 x =
                      (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rw [h5]; simp [capFn]
                  have hcast524 : (((524287 : ℕ) : ℚ) + 1) / ((524287 : ℕ) : ℚ) = (524288 / 524287 : ℚ) := by norm_num
                  rw [hcap524, hcast524, mul_assoc]
                  exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
            · rw [capFn_eq_std no31 h0 h1 h2 h3 h4 h5]
              exact chain_prod_le hL hge3 hdbl

private lemma packing_non_single_split (no31 : Bool) {S P : Finset ℕ} {q81 : ℕ}
    (_h3967 : 3967 ∈ S)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1)
    {B31 B8191 Bbase Bhi : ℚ}
    (hB31_nn : 0 ≤ B31) (hB8191_nn : 0 ≤ B8191) (hBbase_nn : 0 ≤ Bbase) (_hBhi_nn : 0 ≤ Bhi)
    (hB31_cond : (∃ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), 31 ∣ s + 1) → capFn no31 63487 ≤ B31)
    (hB31_one : 1 ≤ B31)
    (hB8191_cond : capFn no31 q81 ≤ B8191) (hB8191_one : 1 ≤ B8191)
    (hBbase_cond :
      (capFn no31 19423 * B31) *
      (((1769282 / 1769280 : ℚ) * B8191) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn no31 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn no31 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤ Bbase)
    (hBhi_cond : ∀ Fhigh : Finset ℕ,
      (∀ s ∈ Fhigh, s.Prime ∧ 3 ≤ s ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
        ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) →
      ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bhi)
    {Bsingle : ℚ}
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Bbase * (Bsingle * Bhi) := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest := forest_cap_bound no31 hP_prop hP_odd31 hP_no31_child
    (fun q hq => hP_uniq q (Or.inl hq)) (fun q hq => hP_sqf q (Or.inl hq))
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F31 := R1.filter (fun s => 31 ∣ s + 1)
  set R2 := R1 \ F31
  set F223 := R2.filter (fun s => 223 ∣ s + 1)
  set R3 := R2 \ F223
  set F8191 := R3.filter (fun s => 8191 ∣ s + 1)
  set R4 := R3 \ F8191
  set Fm17 := R4.filter (fun s => s = 131071)
  set R5 := R4 \ Fm17
  set Fm19 := R5.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R6 := R5 \ Fm19
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fsingle := R8.filter (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
  set Fhigh := R8 \ Fsingle
  have hpart : ∏ s ∈ Starts, capFn no31 s =
      ((∏ s ∈ F607, capFn no31 s) * (∏ s ∈ F31, capFn no31 s)) *
      (((∏ s ∈ F223, capFn no31 s) * (∏ s ∈ F8191, capFn no31 s)) *
       ((∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ Fm19, capFn no31 s))) *
      ((∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ Fc9, capFn no31 s)) *
      ((∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s)) := by
    have hsplit_aux : ∀ (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
        ∏ s ∈ U, capFn no31 s = (∏ s ∈ U.filter p, capFn no31 s) * (∏ s ∈ U \ U.filter p, capFn no31 s) := by
      intro U p _
      have h1 : U = U.filter p ∪ (U \ U.filter p) := (Finset.union_sdiff_of_subset (Finset.filter_subset p U)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 31 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => 223 ∣ s + 1)
    have e4 := hsplit_aux R3 (fun s => 8191 ∣ s + 1)
    have e5 := hsplit_aux R4 (fun s => s = 131071)
    have e6 := hsplit_aux R5 (fun s => ordCompl[2] (s + 1) = 1)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    change ∏ s ∈ Starts, capFn no31 s = (∏ s ∈ F607, capFn no31 s) * (∏ s ∈ R1, capFn no31 s) at e1
    change ∏ s ∈ R1, capFn no31 s = (∏ s ∈ F31, capFn no31 s) * (∏ s ∈ R2, capFn no31 s) at e2
    change ∏ s ∈ R2, capFn no31 s = (∏ s ∈ F223, capFn no31 s) * (∏ s ∈ R3, capFn no31 s) at e3
    change ∏ s ∈ R3, capFn no31 s = (∏ s ∈ F8191, capFn no31 s) * (∏ s ∈ R4, capFn no31 s) at e4
    change ∏ s ∈ R4, capFn no31 s = (∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ R5, capFn no31 s) at e5
    change ∏ s ∈ R5, capFn no31 s = (∏ s ∈ Fm19, capFn no31 s) * (∏ s ∈ R6, capFn no31 s) at e6
    change ∏ s ∈ R6, capFn no31 s = (∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ R7, capFn no31 s) at e7
    change ∏ s ∈ R7, capFn no31 s = (∏ s ∈ Fc9, capFn no31 s) * (∏ s ∈ R8, capFn no31 s) at e8
    change ∏ s ∈ R8, capFn no31 s = (∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s) at e9
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have hcap_nn : ∀ U : Finset ℕ, U ⊆ P → 0 ≤ ∏ s ∈ U, capFn no31 s := fun U hU =>
    Finset.prod_nonneg (fun s hs => le_trans zero_le_one (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hU hs)).2.1)))
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hB_607 : ∏ s ∈ F607, capFn no31 s ≤ capFn no31 19423 := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact capFn_ge_one no31 (by norm_num)
    · refine prod_singleton_cap_le no31 (x := s0) (capFn_ge_one no31 (by norm_num)) (fun s hs => ?_)
      have ⟨hsSt, hd607⟩ := Finset.mem_filter.mp hs
      have ⟨hs0St, hd0607⟩ := Finset.mem_filter.mp hs0
      have hsP := hStP hsSt
      have heq := hP_uniq 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP s0 (hStP hs0St) hd607 hd0607
      have hsI := hP_prop s hsP
      exact ⟨heq, start_607_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP) (hP_odd31 s hsP)⟩
  have hB_31 : ∏ s ∈ F31, capFn no31 s ≤ B31 := by
    rcases F31.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact hB31_one
    · have hex31 : ∃ s ∈ Starts, 31 ∣ s + 1 :=
        ⟨s0, hR1St (Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2⟩
      refine prod_singleton_cap_le no31 (x := s0) hB31_one (fun s hs => ?_)
      have ⟨hsR1, hd31⟩ := Finset.mem_filter.mp hs
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R1, hd031⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St hs0R1)
      have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) s hsP s0 hs0P hd31 hd031
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hsI := hP_prop s hsP
      have hcap := start_31_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd31
        (hP_sqf 31 (Or.inr (Or.inl rfl)) s hsP)
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) hno607 (fun r hrp hr2 hrdvd => by
          rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
          · exact (hsNoP r hrP hrdvd).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hno607 hrdvd).elim
          · exact Or.inr (Or.inr (by norm_num))
          · exact Or.inr (Or.inr (hS_prime r hrS).2))
      exact ⟨heq, hcap.trans (hB31_cond hex31)⟩
  have hB_223 : ∏ s ∈ F223, capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · refine prod_singleton_cap_le no31 (x := s0) (by norm_num) (fun s hs => ?_)
      have ⟨hsR2, hd223⟩ := Finset.mem_filter.mp hs
      have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R2, hd0223⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St (hR2R1 hs0R2))
      have heq := hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP s0 hs0P hd223 hd0223
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hno31 : ¬ 31 ∣ s + 1 := fun hd => hsN31 (Finset.mem_filter.mpr ⟨hsR1, hd⟩)
      have hsI := hP_prop s hsP
      refine ⟨heq, start_223_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd223
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) (fun r hrp hr2 hrdvd => ?_)⟩
      rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
      · exact (hsNoP r hrP hrdvd).elim
      · exact (hno31 hrdvd).elim
      · exact Or.inl rfl
      · exact (hno607 hrdvd).elim
      · exact Or.inr (by norm_num)
      · exact Or.inr (hS_prime r hrS).2
  have hB_8191 : ∏ s ∈ F8191, capFn no31 s ≤ B8191 := by
    refine prod_singleton_cap_le no31 (x := q81) hB8191_one (fun s hs => ?_)
    have ⟨hsR3, hd8191⟩ := Finset.mem_filter.mp hs
    have hsP := hStP (hR1St (hR2R1 (hR3R2 hsR3)))
    have heq := hP_uniq 8191 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s hsP q81 hq81P hd8191 hq81_dvd
    exact ⟨heq, heq ▸ hB8191_cond⟩
  have hR4_divS : ∀ s ∈ R4, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hsR4 r hrp hr2 hrdvd
    have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
    have ⟨hsR2, hsN223⟩ := Finset.mem_sdiff.mp hsR3
    have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
    have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · exact (hsN31 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR2, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact (hsN8191 (Finset.mem_filter.mpr ⟨hsR3, hrdvd⟩)).elim
    · exact hrS
  have hR4_ne_spec : ∀ s ∈ R4, s ≠ 16381 ∧ s ≠ 19423 ∧ s ≠ 63487 := fun s hsR4 =>
    ⟨fun h => by
      have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
      exact hsN8191 (Finset.mem_filter.mpr ⟨hsR3, h ▸ (by norm_num : 8191 ∣ 16381 + 1)⟩),
     fun h => by
      have h607S := hR4_divS s hsR4 607 prime_607 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 607 h607S).2; omega,
     fun h => by
      have h31S := hR4_divS s hsR4 31 prime_31 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 31 h31S).2; omega⟩
  have hB_m17 : ∏ s ∈ Fm17, capFn no31 s ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
    refine prod_singleton_cap_le no31 (x := 131071) (by norm_num) (fun s hs => ?_)
    have h131 := (Finset.mem_filter.mp hs).2
    refine ⟨h131, ?_⟩
    rw [h131]; simp [capFn]
  have hB_m19 : ∏ s ∈ Fm19, capFn no31 s ≤ capFn no31 524287 * (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit : ∏ s ∈ Fm19, capFn no31 s =
        (∏ s ∈ Fm19a, capFn no31 s) * (∏ s ∈ Fm31, capFn no31 s) := by
      have h1 : Fm19 = Fm19a ∪ Fm31 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fm19a, capFn no31 s ≤ capFn no31 524287 :=
      prod_singleton_cap_le no31 (x := 524287) (capFn_ge_one no31 (by norm_num))
        (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
    have hcongr : ∏ s ∈ Fm31, capFn no31 s = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
      have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      have hne126 : s ≠ 126943 := fun h => by
        have hd : 3967 ∣ s + 1 := h ▸ by norm_num
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc1, mul_one] at this; exact this.symm
        rw [hpow] at hd
        have := prime_3967.dvd_of_dvd_pow hd
        norm_num at this
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 hne524
    have hB : ∏ s ∈ Fm31, capFn no31 s ≤ (3221225472 / 3221225468 : ℚ) := by
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
        have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
        have hsI := hP_prop s hsP
        have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.2 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fm31, capFn no31 s :=
      hcap_nn Fm31 (Finset.sdiff_subset.trans (((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans (hR2R1.trans (hR1St.trans hStP))))
    exact mul_le_mul hA hB hnnB (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hR6_ne524 : ∀ s ∈ R6, s ≠ 524287 := fun s hsR6 h524 => by
    have ⟨hsR5, hsNm19⟩ := Finset.mem_sdiff.mp hsR6
    have hoc524 : ordCompl[2] (524287 + 1) = 1 := by
      have : (524287 + 1 : ℕ) = 2 ^ 19 := by norm_num
      rw [this, Nat.ordCompl_self_pow]
      exact Nat.prime_two
    exact hsNm19 (Finset.mem_filter.mpr ⟨hsR5, h524 ▸ hoc524⟩)
  have hB_c5 : ∏ s ∈ Fc5, capFn no31 s ≤ capFn no31 126943 :=
    prod_singleton_cap_le no31 (x := 126943) (capFn_ge_one no31 (by norm_num))
      (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
  have hB_c9 : ∏ s ∈ Fc9, capFn no31 s ≤ (2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ) := by
    have hcongr : ∏ s ∈ Fc9, capFn no31 s = ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsR7, _hoc⟩ := Finset.mem_filter.mp hs
      have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
      have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
    rw [hcongr]
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit : ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
        (∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
      have h1 : Fc9 = Fc9a ∪ Fc17 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (2031104 / 2031102 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; norm_num
      · have hEq : Fc9a = {2031103} := by
          ext s; simp only [Finset.mem_singleton]
          exact ⟨fun hs => (Finset.mem_filter.mp hs).2, fun h => h ▸ (Finset.mem_filter.mp hy).2 ▸ hy⟩
        rw [hEq, Finset.prod_singleton]; norm_num
    have hB : ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (779943936 / 779943932 : ℚ) := by
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsC9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc⟩ := Finset.mem_filter.mp hsC9
        have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 hsR6))))))
        have hsI := hP_prop s hsP
        have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsC9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.1 hoc with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_nonneg (fun s hs => by
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)))))))
        have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
        positivity)
    exact mul_le_mul hA hB hnnB (by norm_num)
  have hR8_std : ∀ s ∈ R8, capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro s hsR8
    have ⟨hsR7, _⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
    have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
    have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
    have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
    have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
    exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
  have hB_single : ∏ s ∈ Fsingle, capFn no31 s ≤ Bsingle := by
    have hcongr : ∏ s ∈ Fsingle, capFn no31 s = ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_filter.mp hs).1
    rw [hcongr]
    exact hBsingle_cond Fsingle (fun s hs => by
      have ⟨hsR8, hex⟩ := Finset.mem_filter.mp hs
      exact ⟨hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 hsR8)))))))), hex⟩)
  have hB_high : ∏ s ∈ Fhigh, capFn no31 s ≤ Bhi := by
    have hcongr : ∏ s ∈ Fhigh, capFn no31 s = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_sdiff.mp hs).1
    rw [hcongr]
    refine hBhi_cond Fhigh (fun s hs => ?_)
    have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsR7, hsN3967⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, _⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, hsN1⟩ := Finset.mem_sdiff.mp hsR6
    have hsR4 := hR5R4 hsR5
    have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
    have hsI := hP_prop s hsP
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR4_divS s hsR4,
      fun h1 => hsN1 (Finset.mem_filter.mpr ⟨hsR5, h1⟩), fun w hw heq => ?_⟩
    by_cases hw3967 : w = 3967
    · exact hsN3967 (Finset.mem_filter.mpr ⟨hsR7, hw3967 ▸ heq⟩)
    · exact hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, Finset.mem_erase.mpr ⟨hw3967, hw⟩, heq⟩⟩)
  have hnn_F607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn_F31 := hcap_nn F31 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnn_F223 := hcap_nn F223 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnn_F8191 := hcap_nn F8191 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm17 := hcap_nn Fm17 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm19 := hcap_nn Fm19 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc5 := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc9 := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fsin := hcap_nn Fsingle ((((((((((Finset.filter_subset _ _).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fhi := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hC1 := mul_le_mul hB_607 hB_31 hnn_F31 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC2a := mul_le_mul hB_223 hB_8191 hnn_F8191 (by norm_num)
  have hC2b := mul_le_mul hB_m17 hB_m19 hnn_Fm19 (by norm_num)
  have hC2 := mul_le_mul hC2a hC2b (mul_nonneg hnn_Fm17 hnn_Fm19) (mul_nonneg (by norm_num) hB8191_nn)
  have hC3 := mul_le_mul hB_c5 hB_c9 hnn_Fc9 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC12 := mul_le_mul hC1 hC2 (mul_nonneg (mul_nonneg hnn_F223 hnn_F8191) (mul_nonneg hnn_Fm17 hnn_Fm19))
    (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
  have hC123 := (mul_le_mul hC12 hC3 (mul_nonneg hnn_Fc5 hnn_Fc9)
    (mul_nonneg (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hB8191_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) (by norm_num)))))).trans hBbase_cond
  have hC4 := mul_le_mul hB_single hB_high hnn_Fhi (le_trans hnn_Fsin hB_single)
  have htot : ∏ s ∈ Starts, capFn no31 s ≤ Bbase * (Bsingle * Bhi) := by
    rw [hpart]
    exact mul_le_mul hC123 hC4 (mul_nonneg hnn_Fsin hnn_Fhi) hBbase_nn
  exact hforest.trans htot

private lemma single_S_fiber_bound {S P Fsingle : Finset ℕ}
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hFsin : ∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    {fBound : ℕ → ℚ}
    (hf : ∀ w ∈ S.erase 3967,
      (w % 3 = 2 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) ≤ fBound w) ∧
      (w % 3 = 1 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) ≤ fBound w ∨
        (¬ (2 * w - 1).Prime ∧ (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) ≤ fBound w))) :
    ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ w ∈ S.erase 3967, fBound w := by
  classical
  have hmaps : ∀ s ∈ Fsingle, ordCompl[2] (s + 1) ∈ S.erase 3967 := fun s hs => by
    obtain ⟨w, hw, heq⟩ := (hFsin s hs).2
    rwa [heq]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_le_prod (fun w _ => Finset.prod_nonneg (fun s hs => ?_)) (fun w hw => ?_)
  · have hsP := (hFsin s (Finset.mem_filter.mp hs).1).1
    have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
    positivity
  · have hwS := (Finset.mem_erase.mp hw).2
    have hwI := hS_prime w hwS
    have hw3 : w % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq prime_3 hwI.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hwm2 : w % 3 = 2
    · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
        (z0 := 2 * w) (by omega) (fun s hs => by
        have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
        have hsI := hP_prop s (hFsin s hsF).1
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc] at this; exact this.symm
        have heven := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have he1 : 1 ≤ (s + 1).factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
        obtain ⟨t, ht⟩ := heven
        refine ⟨t - 1, ?_⟩
        rw [hpow, ht]
        have hexp : t + t = 2 * (t - 1) + 2 := by omega
        rw [hexp, pow_add, pow_mul]; norm_num; ring)
      have heq : (3 * ((2 * w : ℕ) : ℚ)) / (3 * ((2 * w : ℕ) : ℚ) - 4) =
          (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) := by
        push_cast
        have hpos : (0 : ℚ) < 3 * (w : ℚ) - 2 := by
          have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
          linarith only [hw3967]
        rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
      exact (hfac.trans_eq heq).trans ((hf w hw).1 hwm2)
    · have hwm1 : w % 3 = 1 := by omega
      rcases (hf w hw).2 hwm1 with hstd | ⟨hcomp, hmiss⟩
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hwm1 hoc
          refine ⟨t, ?_⟩
          rw [ht, pow_succ', pow_mul]; norm_num)
        exact hfac.trans hstd
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := 4 * w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hwm1 hoc
          have ht1 : 1 ≤ t := by
            by_contra ht0
            have ht_eq : t = 0 := by omega
            rw [ht_eq] at ht; norm_num at ht
            have hs_eq : s = 2 * w - 1 := by omega
            exact hcomp (hs_eq ▸ hsI.1)
          refine ⟨t - 1, ?_⟩
          rw [ht]
          have hexp : 2 * t + 1 = 1 + 2 * (t - 1) + 2 := by omega
          rw [hexp, pow_add, pow_add, pow_one, pow_mul]; norm_num; ring)
        have heq : (3 * ((4 * w : ℕ) : ℚ)) / (3 * ((4 * w : ℕ) : ℚ) - 4) =
            (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) := by
          push_cast
          have hpos : (0 : ℚ) < 3 * (w : ℚ) - 1 := by
            have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
            linarith only [hw3967]
          rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
        exact (hfac.trans_eq heq).trans hmiss

private lemma packing_q81_ne_16381_false {S P : Finset ℕ} {q81 : ℕ}
    (h3967 : 3967 ∈ S) (hcard2 : 2 ≤ S.card) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hz2 : ∃ z ∈ S, z % 3 = 2)
    (hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1) (hq81_ge : 262111 ≤ q81) : False := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 hcard4 hadm hwt hw
  have hcap_q81 : capFn false q81 ≤ (262112 / 262110 : ℚ) := by
    have hne16 : q81 ≠ 16381 := by omega
    have hne19 : q81 ≠ 19423 := by omega
    have hne63 : q81 ≠ 63487 := by omega
    have hne126 : q81 ≠ 126943 := by omega
    have hne131 : q81 ≠ 131071 := by omega
    dsimp only [capFn]
    simp only [hne16, hne19, hne63, hne126, hne131, if_false]
    split_ifs
    · norm_num
    · have hq : (262111 : ℚ) ≤ (q81 : ℚ) := by exact_mod_cast hq81_ge
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith only [hq]
  have hbase_le :
      (capFn false 19423 * capFn false 63487) *
      (((1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ)) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
      (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ) := by
    simp only [capFn, if_true]
    have h2 : ((1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ)) *
        (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
         (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
          (3221225472 / 3221225468 : ℚ))) ≤ (100001981 / 100000000 : ℚ) :=
      (mul_le_mul chunkQ_2a chunk_m_both (by positivity) (by norm_num)).trans chunkQ_2
    have h12 := mul_le_mul chunkQ_1 h2 (by positivity) (by norm_num)
    exact mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)
  have hmain := packing_non_single_split false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
    hP_div hP_uniq hP_sqf hq81P hq81_dvd
    (B31 := capFn false 63487) (B8191 := 262112 / 262110)
    (Bbase := (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ))
    (Bhi := 100000100 / 100000000) (Bsingle := 100008722 / 100000000)
    (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => le_rfl) (capFn_ge_one false (by norm_num)) hcap_q81 (by norm_num) hbase_le
    (fun Fhigh hF => higher_S_bound_7756 h3967 hcard4 hS_prime hother hF)
    (fun Fsingle hFsin =>
      (single_S_fiber_bound hS_prime hP_prop hFsin
        (fBound := fun w => if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
          else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4))
        (fun w _ => ⟨fun h2 => by rw [if_pos h2], fun h1 => Or.inl (by rw [if_neg (by omega)])⟩)).trans
        (single_S_product_bound h3967 hcard2 hcard4 hadm hwt hz2))
  have hprod_le :
      ((100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ)) *
        ((100008722 / 100000000 : ℚ) * (100000100 / 100000000 : ℚ)) ≤
      (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) *
        (100000915 / 100000000 : ℚ) * (100008825 / 100000000 : ℚ) :=
    mul_le_mul_of_nonneg_left chunkQ_4 (by norm_num)
  linarith only [hP_lo, hmain, hprod_le, chunkQ_grand]

private lemma packing_base_and_high_bound {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (h16381P : 16381 ∈ P)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (100015685 / 100000000 : ℚ) * Bsingle := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hbase_step : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) := by
    by_cases h31 : ∃ s ∈ Starts, 31 ∣ s + 1
    · obtain ⟨s31, hs31St, hd31⟩ := h31
      have ⟨hs31P, hs31NoP⟩ := Finset.mem_filter.mp hs31St
      have hno31_child : ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r := by
        intro c hcP ⟨x, hxP, hxc⟩ r hrp hr2 hrdvd
        rcases hP_div c hcP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
        · exact le_trans (by norm_num) (hP_prop r hrP).2.1
        · have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) c hcP s31 hs31P hrdvd hd31
          exact (hs31NoP x hxP (heq ▸ hxc)).elim
        · exact le_rfl
        · norm_num
        · norm_num
        · exact le_trans (by norm_num) (hS_prime r hrS).2
      have hbaseA :
          (capFn true 19423 * capFn true 63487) *
          (((1769282 / 1769280 : ℚ) * capFn true 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkA_2a chunk_m_both (by positivity) (by norm_num)).trans chunkA_2
        have h12 := mul_le_mul chunkA_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkA_3 (by positivity) (by norm_num)).trans chunkA_base
      exact packing_non_single_split true h3967 hS_prime hP_prop hP_odd31 (fun _ => hno31_child)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := capFn true 63487) (B8191 := capFn true 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
        (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
        (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) le_rfl (capFn_ge_one true (by norm_num))
        hbaseA (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
    · have hbaseB :
          (capFn false 19423 * (1 : ℚ)) *
          (((1769282 / 1769280 : ℚ) * capFn false 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkB_2a chunk_m_both (by positivity) (by norm_num)).trans chunkB_2
        have h12 := mul_le_mul chunkB_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)).trans chunkB_base
      exact packing_non_single_split false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := 1) (B8191 := capFn false 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (by norm_num) (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num)
        (fun hex => (h31 hex).elim) le_rfl le_rfl (capFn_ge_one false (by norm_num))
        hbaseB (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
  refine hbase_step.trans ?_
  have hre : (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) =
      ((100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ)) * Bsingle := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right chunk_base_hi hBsingle_nn



/- ### 9. Extra packing inequalities for `65537 ≤ z0` -/

private lemma chunk_h1_miss_contra :
    (100015685 / 100000000 : ℚ) *
      (((3 * 16000 : ℚ) / (3 * 16000 - 1)) * ((3 * 65537 : ℚ) / (3 * 65537 - 2))) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_h1_bigw_contra :
    (100015685 / 100000000 : ℚ) *
      (((3 * 38700 : ℚ) / (3 * 38700 - 4)) * ((3 * 65537 : ℚ) / (3 * 65537 - 2))) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

/- ### 10. Verified Pratt-Lucas primality engine (pure kernel Bool) -/

private def smallPrimeCheck (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 5000 &&
    (List.range 72).all (fun d => Nat.blt d 2 || Nat.blt p (d * d) || (p % d != 0))

private lemma prime_of_smallPrimeCheck {p : ℕ} (h : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne] at h
  obtain ⟨⟨h2, h5000⟩, hall⟩ := h
  have hne1 : p ≠ 1 := by omega
  have hmf := Nat.minFac_prime hne1
  by_cases heq : p.minFac = p
  · exact heq ▸ hmf
  · have hsq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega) (fun hp => heq (Nat.Prime.minFac_eq hp))
      simpa [sq] using this
    have hd72 : p.minFac < 72 := by
      by_contra hge
      push Not at hge
      have hmul := Nat.mul_le_mul hge hge
      omega
    have h2d : 2 ≤ p.minFac := hmf.two_le
    have hdiv : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    rcases hall p.minFac hd72 with (hlt | hgt) | hne
    · omega
    · omega
    · exact (hne hdiv).elim

private lemma prime_mem_of_dvd_foldl {q : ℕ} (hq : q.Prime) :
    ∀ (facs : List (ℕ × ℕ)) (m : ℕ),
      (∀ qe ∈ facs, qe.1.Prime) →
      q ∣ facs.foldl (fun acc qe => acc * qe.1 ^ qe.2) m →
      q ∣ m ∨ ∃ qe ∈ facs, q = qe.1
  | [], m, _, hd => Or.inl hd
  | qe :: rest, m, hpr, hd => by
    simp only [List.foldl_cons] at hd
    rcases prime_mem_of_dvd_foldl hq rest (m * qe.1 ^ qe.2)
      (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hd with h1 | ⟨x, hx, rfl⟩
    · rcases hq.dvd_mul.mp h1 with hm | hp
      · exact Or.inl hm
      · have hqd : q ∣ qe.1 := hq.dvd_of_dvd_pow hp
        have hqp : qe.1.Prime := hpr qe (List.mem_cons_self ..)
        exact Or.inr ⟨qe, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hqp).mp hqd⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private lemma prime_of_totient_ge {p : ℕ} (hp2 : 2 < p) (hge : p - 1 ≤ Nat.totient p) : p.Prime := by
  by_contra hnot
  have hne1 : p ≠ 1 := by omega
  have hmf := Nat.minFac_prime hne1
  set d := p.minFac
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_pos : 0 < d := hmf.pos
  have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun h => hnot (h ▸ hmf))
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    have ⟨hxr, hxc⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hxr⟩⟩
    · rintro rfl
      have hgcd : Nat.gcd p d = d := Nat.gcd_eq_right hd_dvd
      have h1 : d = 1 := by rw [← hgcd]; exact hxc.gcd_eq_one
      exact hmf.ne_one h1
    · rintro rfl
      have h1 : p = 1 := by simpa [Nat.Coprime] using hxc
      omega
  have hcard_le := Finset.card_le_card hsub
  have h0in : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hdin : d ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨hd_pos.ne', Finset.mem_range.mpr hd_lt⟩
  rw [Finset.card_erase_of_mem hdin, Finset.card_erase_of_mem h0in, Finset.card_range] at hcard_le
  have htot : Nat.totient p = ((Finset.range p).filter p.Coprime).card := by
    rw [Nat.totient_eq_card_coprime]
  omega

private def lucasCertValid (known : List ℕ) (p bits a : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 2 p && Nat.blt p (2 ^ bits) && Nat.blt 0 a && Nat.blt a p &&
    facs.all (fun qe => List.elem qe.1 known && Nat.blt 0 qe.2) &&
    (facs.foldl (fun acc qe => acc * qe.1 ^ qe.2) 1 == p - 1) &&
    (mpow p bits a (p - 1) == 1) &&
    facs.all (fun qe => mpow p bits a ((p - 1) / qe.1) != 1)

private lemma prime_of_lucasCertValid {known : List ℕ} {p bits a : ℕ} {facs : List (ℕ × ℕ)}
    (hknown : ∀ q ∈ known, q.Prime) (hcert : lucasCertValid known p bits a facs = true) : p.Prime := by
  simp only [lucasCertValid, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true,
    beq_iff_eq, bne_iff_ne] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hp2, hplt⟩, ha0⟩, hap⟩, hfacs⟩, hfold⟩, hpow1⟩, hsub⟩ := hcert
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have htop : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← mpow_cast bits a (p - 1) (by omega), hpow1, Nat.cast_one]
  have hsub_z : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
    intro q hq hqd
    have hpr_facs : ∀ qe ∈ facs, qe.1.Prime := fun qe hqe =>
      hknown qe.1 (List.mem_of_elem_eq_true (hfacs qe hqe).1)
    rcases prime_mem_of_dvd_foldl hq facs 1 hpr_facs (hfold.symm ▸ hqd) with h1 | ⟨qe, hqe, rfl⟩
    · exact absurd (Nat.dvd_one.mp h1) hq.ne_one
    · intro heq
      have hne := hsub qe hqe
      have hlt_exp : (p - 1) / qe.1 < 2 ^ bits := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [← mpow_cast bits a ((p - 1) / qe.1) hlt_exp] at heq
      have hval := congrArg ZMod.val heq
      have hm_lt : mpow p bits a ((p - 1) / qe.1) < p := mpow_lt (by omega) _ _ _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt, ZMod.val_one p] at hval
      exact hne hval
  have hord_a : orderOf (a : ZMod p) = p - 1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) htop hsub_z
  have hunit : IsUnit (a : ZMod p) := by
    refine isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), ?_⟩
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact htop
  obtain ⟨u, hu⟩ := hunit
  have hord_u : orderOf u = p - 1 := by
    have h1 : orderOf ((Units.coeHom (ZMod p)) u) = orderOf u :=
      orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u
    rw [Units.coeHom_apply, hu] at h1
    exact h1.symm.trans hord_a
  have hdvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_u, ZMod.card_units_eq_totient] at hdvd
  exact prime_of_totient_ge hp2 (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd)

private def checkCertList : List ℕ → List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | known, (p, bits, a, facs) :: rest =>
    lucasCertValid known p bits a facs && checkCertList (p :: known) rest

private lemma all_prime_of_checkCertList :
    ∀ (certs : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
      (∀ q ∈ known, q.Prime) →
      checkCertList known certs = true →
      ∀ p ∈ known ++ certs.map Prod.fst, p.Prime
  | [], known, hknown, _, p, hp => by
    simp only [List.map_nil, List.append_nil] at hp
    exact hknown p hp
  | (p0, b0, a0, facs0) :: rest, known, hknown, hchk, p, hp => by
    simp only [checkCertList, Bool.and_eq_true] at hchk
    have hp0 : p0.Prime := prime_of_lucasCertValid hknown hchk.1
    have hknown' : ∀ q ∈ p0 :: known, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp0
      · exact hknown q hq'
    have hrest := all_prime_of_checkCertList rest (p0 :: known) hknown' hchk.2
    refine hrest p ?_
    simp only [List.mem_append, List.map_cons, List.mem_cons] at hp ⊢
    rcases hp with h1 | (rfl | h2)
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h2

private def smallPrimeList : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 103, 107, 113, 127,
  131, 139, 149, 151, 157, 163, 167, 181, 193, 197, 229, 239, 257, 277,
  283, 293, 373, 379, 397, 433, 449, 457, 521, 541, 557, 571, 601, 619,
  643, 647, 677, 769, 797, 929, 937, 953, 1061, 1129, 1151, 1213, 1217, 1249,
  1327, 1553, 2207, 2297, 2381, 2539, 2551, 2609, 2671, 2729, 2749, 2753, 3079, 3163,
  3181, 3469, 3533, 3671, 3709, 4073, 4603, 4759, 4967
]

private def certList : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (5197, 13, 7, [(2, 2), (3, 1), (433, 1)]),
  (5431, 13, 3, [(2, 1), (3, 1), (5, 1), (181, 1)]),
  (7103, 13, 5, [(2, 1), (53, 1), (67, 1)]),
  (8147, 13, 2, [(2, 1), (4073, 1)]),
  (9109, 14, 10, [(2, 2), (3, 2), (11, 1), (23, 1)]),
  (9199, 14, 3, [(2, 1), (3, 2), (7, 1), (73, 1)]),
  (9319, 14, 3, [(2, 1), (3, 1), (1553, 1)]),
  (9739, 14, 3, [(2, 1), (3, 2), (541, 1)]),
  (10321, 14, 7, [(2, 4), (3, 1), (5, 1), (43, 1)]),
  (10861, 14, 2, [(2, 2), (3, 1), (5, 1), (181, 1)]),
  (11969, 14, 3, [(2, 6), (11, 1), (17, 1)]),
  (14029, 14, 6, [(2, 2), (3, 1), (7, 1), (167, 1)]),
  (15289, 14, 11, [(2, 3), (3, 1), (7, 2), (13, 1)]),
  (17029, 15, 10, [(2, 2), (3, 2), (11, 1), (43, 1)]),
  (18121, 15, 23, [(2, 3), (3, 1), (5, 1), (151, 1)]),
  (18979, 15, 2, [(2, 1), (3, 1), (3163, 1)]),
  (47881, 16, 29, [(2, 3), (3, 2), (5, 1), (7, 1), (19, 1)]),
  (194017, 18, 5, [(2, 5), (3, 1), (43, 1), (47, 1)]),
  (70529, 17, 3, [(2, 7), (19, 1), (29, 1)]),
  (564233, 20, 3, [(2, 3), (70529, 1)]),
  (142771, 18, 2, [(2, 1), (3, 1), (5, 1), (4759, 1)]),
  (856627, 20, 2, [(2, 1), (3, 1), (142771, 1)]),
  (2256931, 22, 31, [(2, 1), (3, 3), (5, 1), (13, 1), (643, 1)]),
  (2424833, 22, 3, [(2, 16), (37, 1)]),
  (7282577, 23, 3, [(2, 4), (7, 3), (1327, 1)]),
  (11981117, 24, 2, [(2, 2), (7, 1), (449, 1), (953, 1)]),
  (11131, 14, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]),
  (45592577, 26, 3, [(2, 12), (11131, 1)]),
  (68219341, 27, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (59, 1), (2753, 1)]),
  (116521231, 27, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (127, 1), (257, 1)]),
  (136438681, 28, 26, [(2, 3), (3, 1), (5, 1), (7, 1), (59, 1), (2753, 1)]),
  (139929721, 28, 22, [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (41, 1), (239, 1)]),
  (144177181, 28, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (283, 1), (1213, 1)]),
  (183480571, 28, 12, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (43, 1), (521, 1)]),
  (191697871, 28, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (71, 1)]),
  (206338861, 28, 10, [(2, 2), (3, 3), (5, 1), (7, 1), (13, 2), (17, 1), (19, 1)]),
  (233042461, 28, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (127, 1), (257, 1)]),
  (266135521, 28, 26, [(2, 5), (3, 1), (5, 1), (7, 1), (103, 1), (769, 1)]),
  (311716681, 29, 17, [(2, 3), (3, 1), (5, 1), (11, 1), (107, 1), (2207, 1)]),
  (311975221, 29, 6, [(2, 2), (3, 1), (5, 1), (23, 1), (181, 1), (1249, 1)]),
  (328217821, 29, 11, [(2, 2), (3, 1), (5, 1), (7, 1), (23, 1), (61, 1), (557, 1)]),
  (366961141, 29, 6, [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (43, 1), (521, 1)]),
  (371526541, 29, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (47, 1), (59, 1)]),
  (383395741, 29, 31, [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (71, 1)]),
  (385059001, 29, 7, [(2, 3), (3, 1), (5, 3), (37, 1), (3469, 1)]),
  (407522701, 29, 2, [(2, 2), (3, 2), (5, 2), (13, 1), (61, 1), (571, 1)]),
  (412677721, 29, 31, [(2, 3), (3, 3), (5, 1), (7, 1), (13, 2), (17, 1), (19, 1)]),
  (459620881, 29, 7, [(2, 4), (3, 1), (5, 1), (31, 1), (163, 1), (379, 1)]),
  (464179981, 29, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (277, 1), (2539, 1)]),
  (536248501, 29, 6, [(2, 2), (3, 1), (5, 3), (131, 1), (2729, 1)]),
  (556077901, 30, 6, [(2, 2), (3, 1), (5, 2), (7, 1), (23, 1), (29, 1), (397, 1)]),
  (573622321, 30, 7, [(2, 4), (3, 1), (5, 1), (29, 1), (73, 1), (1129, 1)]),
  (623433361, 30, 14, [(2, 4), (3, 1), (5, 1), (11, 1), (107, 1), (2207, 1)]),
  (673775341, 30, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (23, 1), (3671, 1)]),
  (19141, 15, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]),
  (732717481, 30, 7, [(2, 3), (3, 1), (5, 1), (11, 1), (29, 1), (19141, 1)])
]

private def primeTable : List ℕ := smallPrimeList ++ certList.map Prod.fst

private lemma smallPrimeList_all_prime : ∀ p ∈ smallPrimeList, p.Prime := by
  have hall : smallPrimeList.all smallPrimeCheck = true := by decide
  intro p hp
  exact prime_of_smallPrimeCheck (List.all_eq_true.mp hall p hp)

private lemma primeTable_all_prime : ∀ p ∈ primeTable, p.Prime := by
  have hchk : checkCertList smallPrimeList certList = true := by decide
  exact all_prime_of_checkCertList certList smallPrimeList smallPrimeList_all_prime hchk

private lemma prime_2424833 : Nat.Prime 2424833 :=
  primeTable_all_prime 2424833 (List.mem_of_elem_eq_true (by decide))

private lemma prime_45592577 : Nat.Prime 45592577 :=
  primeTable_all_prime 45592577 (List.mem_of_elem_eq_true (by decide))

/- ### 11. Elementary modular order & clean-context Fermat-seed bound `65537 ≤ z0` -/

private lemma add_one_dvd_one_add_pow_odd (a k : ℕ) : a + 1 ∣ 1 + a ^ (2 * k + 1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have ha : (a : ZMod (a + 1)) = -1 := by
    have h0 : ((a + 1 : ℕ) : ZMod (a + 1)) = 0 := ZMod.natCast_self (a + 1)
    push_cast at h0
    linear_combination h0
  push_cast
  rw [ha, Odd.neg_one_pow ⟨k, rfl⟩]
  ring

private lemma exists_prime_mod3_eq2_dvd : ∀ {m : ℕ}, m % 3 = 2 → ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : 1 < m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    rcases hpd with ⟨q, hq⟩
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have h3m : 3 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h0) ⟨q, hq⟩
      have h3m0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
      omega
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, ⟨q, hq⟩, hp2⟩
    · have hp1 : p % 3 = 1 := by omega
      have hq_mod : q % 3 = 2 := by
        have : m % 3 = (p * q) % 3 := by rw [hq]
        rw [Nat.mul_mod, hp1] at this
        omega
      have hq_lt : q < m := by
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq; omega
          · exact hpos
        have hp2le : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨r, hrp, hrd, hr2⟩ := ih q hq_lt hq_mod
      exact ⟨r, hrp, dvd_trans hrd ⟨p, by linarith⟩, hr2⟩

private lemma two_pow_succ_dvd_sub_one {p a k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ^ k ∣ a) (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (k + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2neg : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2top : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h2neg]; norm_num
  have h2ne1 : (2 : ZMod p) ^ a ≠ 1 := by
    rw [h2neg]
    intro h
    have h2z : (2 : ZMod p) = 0 := by linear_combination -h
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
  have hord_dvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_of_pow_eq_one h2top
  have hord_ndvd_a : ¬ orderOf (2 : ZMod p) ∣ a := fun hd =>
    h2ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
  have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2nz)
  have ha_pos : a ≠ 0 := by
    rintro rfl
    simp at h2ne1
  set j := a.factorization 2
  set m := ordCompl[2] a
  have ha_eq : 2 ^ j * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hkj : k ≤ j := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos).mp hk
  set d := orderOf (2 : ZMod p)
  have hd_pos : d ≠ 0 := by
    intro h0
    rw [h0] at hord_dvd_p1
    have hp1 : p - 1 = 0 := zero_dvd_iff.mp hord_dvd_p1
    have := hp.two_le
    omega
  have hd_eq : 2 ^ (d.factorization 2) * ordCompl[2] d = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have h2a_eq : 2 ^ (j + 1) * m = 2 * a := by rw [pow_succ', mul_assoc, ha_eq]
  have hd_odd_dvd : ordCompl[2] d ∣ m := by
    have h1 : ordCompl[2] d ∣ 2 ^ (j + 1) * m := by
      rw [h2a_eq]; exact dvd_trans (Nat.ordCompl_dvd d 2) hord_dvd_2a
    have hcop : Nat.Coprime (ordCompl[2] d) (2 ^ (j + 1)) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hd_pos)).symm).pow_right _
    exact hcop.dvd_of_dvd_mul_left h1
  have hdj : j + 1 ≤ d.factorization 2 := by
    by_contra hlt
    push Not at hlt
    have hle : d.factorization 2 ≤ j := by omega
    have h2dvd : 2 ^ (d.factorization 2) ∣ 2 ^ j := pow_dvd_pow 2 hle
    have hd_dvd_a : d ∣ a := by
      rw [← hd_eq, ← ha_eq]
      exact mul_dvd_mul h2dvd hd_odd_dvd
    exact hord_ndvd_a hd_dvd_a
  exact dvd_trans (pow_dvd_pow 2 (Nat.add_le_add_right hkj 1))
    (dvd_trans (pow_dvd_pow 2 hdj) (dvd_trans (Nat.ordProj_dvd d 2) hord_dvd_p1))

private lemma zmod_7933_pow_neg_one {w e : ℕ} (hw : w.Prime) (hwne : w ≠ 7933)
    (hdvd : 7933 ∣ 1 + w ^ e) (hn4 : ¬ 4 ∣ e) :
    (Odd e ∧ mpow 7933 11 w 1983 = 7932 ∧ w + 1 ∣ 1 + w ^ e) ∨
    (∃ m, Odd m ∧ e = 2 * m ∧ (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 = 7932 ∧ w ^ 2 + 1 ∣ 1 + w ^ e) := by
  have : Fact (Nat.Prime 7933) := ⟨prime_7933⟩
  have hw_nz : (w : ZMod 7933) ≠ 0 := by
    intro h
    have h79w : 7933 ∣ w := (ZMod.natCast_eq_zero_iff w 7933).mp h
    exact hwne ((Nat.prime_dvd_prime_iff_eq prime_7933 hw).mp h79w).symm
  have hpow_neg : (w : ZMod 7933) ^ e = -1 := by
    have h0 : ((1 + w ^ e : ℕ) : ZMod 7933) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have haux : ∀ (b : ZMod 7933) (m : ℕ), b ≠ 0 → Odd m → b ^ m = -1 → b ^ 1983 = -1 := by
    intro b m hbnz hm hbm
    have htop : b ^ (2 * m) = 1 := by rw [mul_comm, pow_mul, hbm]; norm_num
    have hne1 : b ^ m ≠ 1 := by
      rw [hbm]
      intro h
      have h2z : (2 : ZMod 7933) = 0 := by linear_combination -h
      have h2d : 7933 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 7933).mp (by simpa using h2z)
      have := Nat.le_of_dvd (by norm_num) h2d
      omega
    have hd_2m : orderOf b ∣ 2 * m := orderOf_dvd_of_pow_eq_one htop
    have hd_nm : ¬ orderOf b ∣ m := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hd_7932 : orderOf b ∣ 7932 :=
      orderOf_dvd_of_pow_eq_one (by simpa using ZMod.pow_card_sub_one_eq_one hbnz)
    obtain ⟨t, rfl⟩ := hm
    have hnd4 : ¬ 4 ∣ orderOf b := fun h4 => by
      rcases dvd_trans h4 hd_2m with ⟨q, hq⟩
      omega
    have h2d : 2 ∣ orderOf b := by
      by_contra h2
      have hcop : Nat.Coprime (orderOf b) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      exact hd_nm (hcop.dvd_of_dvd_mul_left hd_2m)
    have hd_3966 : orderOf b ∣ 3966 := by
      rcases h2d with ⟨u, hu⟩
      have hu_n2 : ¬ 2 ∣ u := fun h2u => hnd4 (by rcases h2u with ⟨v, rfl⟩; exact ⟨v, by omega⟩)
      have hu_dvd : u ∣ 2 * 1983 := by
        rw [hu, show (7932 : ℕ) = 2 * (2 * 1983) by norm_num] at hd_7932
        exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp hd_7932
      have hcop : Nat.Coprime u 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hu_n2).symm
      have hu_1983 : u ∣ 1983 := hcop.dvd_of_dvd_mul_left hu_dvd
      rw [hu, show (3966 : ℕ) = 2 * 1983 by norm_num]
      exact mul_dvd_mul_left 2 hu_1983
    have hd_n1983 : ¬ orderOf b ∣ 1983 := fun h => by
      rcases dvd_trans h2d h with ⟨q, hq⟩
      omega
    have hsq : (b ^ 1983) ^ 2 = 1 := by
      rw [← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hd_3966
    have hne : b ^ 1983 ≠ 1 := fun h => hd_n1983 (orderOf_dvd_iff_pow_eq_one.mpr h)
    have hfac : (b ^ 1983 - 1) * (b ^ 1983 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · linear_combination h2
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | hodd
  · right
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨t, rfl⟩
      exact hn4 ⟨t, by omega⟩
    have h2m : m + m = 2 * m := by omega
    rw [h2m] at hpow_neg ⊢
    have hsq_nz : ((w : ZMod 7933) ^ 2) ≠ 0 := pow_ne_zero 2 hw_nz
    have hsq_neg : ((w : ZMod 7933) ^ 2) ^ m = -1 := by rw [← pow_mul]; exact hpow_neg
    have h3966 : (w : ZMod 7933) ^ 3966 = -1 := by
      have := haux ((w : ZMod 7933) ^ 2) m hsq_nz hm_odd hsq_neg
      rw [← pow_mul] at this
      exact this
    have hmp : (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 = 7932 := by
      have h1 : (((mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 : ℕ) : ZMod 7933) = -1 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, mpow_cast 11 w 1983 (by norm_num), ← pow_two, ← pow_mul]
        exact h3966
      have hval := congrArg ZMod.val h1
      have hlt : (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 < 7933 := Nat.mod_lt _ (by norm_num)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_neg_one] at hval
      exact hval
    obtain ⟨k, hk⟩ := hm_odd
    have hdiv : w ^ 2 + 1 ∣ 1 + w ^ (2 * m) := by
      rw [hk, pow_mul]
      exact add_one_dvd_one_add_pow_odd (w ^ 2) k
    exact ⟨m, ⟨k, hk⟩, rfl, hmp, hdiv⟩
  · left
    have h1983 : (w : ZMod 7933) ^ 1983 = -1 := haux (w : ZMod 7933) e hw_nz hodd hpow_neg
    have hmp : mpow 7933 11 w 1983 = 7932 := by
      have h1 : ((mpow 7933 11 w 1983 : ℕ) : ZMod 7933) = -1 := by
        rw [mpow_cast 11 w 1983 (by norm_num)]; exact h1983
      have hval := congrArg ZMod.val h1
      have hlt := mpow_lt (m := 7933) (by norm_num) 11 w 1983
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_neg_one] at hval
      exact hval
    obtain ⟨k, hk⟩ := hodd
    have hdiv : w + 1 ∣ 1 + w ^ e := by
      rw [hk]
      exact add_one_dvd_one_add_pow_odd w k
    exact ⟨⟨k, hk⟩, hmp, hdiv⟩

private lemma checkF6_sieve :
    (List.range 171).all (fun k => 67280421310721 % (384 * k + 257) != 0) = true := by
  decide

private lemma checkF7_sieve :
    (List.range 86).all (fun k => (2 ^ 128 + 1) % (768 * k + 257) != 0) = true := by
  decide

private lemma checkF8_sieve :
    (List.range 43).all (fun k => (2 ^ 256 + 1) % (1536 * k + 1025) != 0) = true := by
  decide

private lemma f9_2424833_dvd : 2424833 ∣ 2 ^ 512 + 1 := by
  have h1 : mpow 2424833 10 2 512 = 2424832 := by decide
  have h2 := mpow_cast (m := 2424833) 10 2 512 (by norm_num)
  rw [h1] at h2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← h2,
      ← Nat.cast_one, ← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff (2424832 + 1) 2424833).mpr (by norm_num)

private lemma f10_45592577_dvd : 45592577 ∣ 2 ^ 1024 + 1 := by
  have h1 : mpow 45592577 11 2 1024 = 45592576 := by decide
  have h2 := mpow_cast (m := 45592577) 11 2 1024 (by norm_num)
  rw [h1] at h2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← h2,
      ← Nat.cast_one, ← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff (45592576 + 1) 45592577).mpr (by norm_num)

private lemma z0_ge_65537_of_64 {a z0 : ℕ}
    (ha_pos : 0 < a) (h64a : 64 ∣ a) (h4096 : a % 4096 ≠ 2048) (h8192 : a % 8192 ≠ 4096)
    (hz0p : z0.Prime) (hz0m3 : z0 % 3 = 2) (hz0dvd : z0 ∣ 2 ^ a + 1)
    (hfermat : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 3 = 2 → p = z0) :
    65537 ≤ z0 := by
  have hz0_ge2 : 2 ≤ z0 := hz0p.two_le
  have hz0ne2 : z0 ≠ 2 := by
    intro h; rw [h] at hz0dvd
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
    have h1 : (2 ^ a + 1) % 2 = 1 := by rw [hk, pow_succ, Nat.add_mod, Nat.mul_mod]; norm_num
    have h0 : (2 ^ a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hz0dvd
    omega
  have h2pow_mod3 : ∀ r : ℕ, (2 ^ (2 ^ (r + 1)) + 1) % 3 = 2 := by
    intro r
    have h4 : 2 ^ (2 ^ (r + 1)) = 4 ^ (2 ^ r) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']
    rw [h4, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hsub_ferm : ∀ k : ℕ, 2 ^ k ∣ a → a % 2 ^ (k + 1) = 2 ^ k → 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
    intro k h2k hrem
    rcases h2k with ⟨m, hm⟩
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨t, rfl⟩
      have : 2 ^ (k + 1) ∣ a := ⟨t, by rw [hm, pow_succ']; ring⟩
      have h0 : a % 2 ^ (k + 1) = 0 := Nat.mod_eq_zero_of_dvd this
      have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    obtain ⟨t, rfl⟩ := hm_odd
    rw [hm, pow_mul, add_comm ((2 ^ (2 ^ k)) ^ (2 * t + 1)) 1]
    exact add_one_dvd_one_add_pow_odd (2 ^ (2 ^ k)) t
  have h64m : a % 64 = 0 := Nat.mod_eq_zero_of_dvd h64a
  by_cases h128 : a % 128 = 64
  · have hF6 : 2 ^ 64 + 1 ∣ 2 ^ a + 1 :=
      hsub_ferm 6 (by rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; exact h64a)
        (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num, show (2 : ℕ) ^ 6 = 64 by norm_num]; exact h128)
    have hF6_eq : 2 ^ 64 + 1 = 274177 * 67280421310721 := by norm_num
    obtain ⟨p, hp, hpd, hpm3⟩ := exists_prime_mod3_eq2_dvd (m := 67280421310721) (by norm_num)
    have hpa : p ∣ 2 ^ a + 1 := dvd_trans hpd (dvd_trans ⟨274177, by rw [hF6_eq]; ring⟩ hF6)
    have hpz : p = z0 := hfermat p hp hpa hpm3
    rw [hpz] at hpd
    have h128z : 128 ∣ z0 - 1 := by
      simpa using two_pow_succ_dvd_sub_one (k := 6) hz0p hz0ne2
        (by rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; exact h64a) hz0dvd
    have h128zm : (z0 - 1) % 128 = 0 := Nat.mod_eq_zero_of_dvd h128z
    have hzmod : z0 % 384 = 257 := by omega
    by_contra hlt
    push Not at hlt
    have hklt : z0 / 384 < 171 := by omega
    have heq : 384 * (z0 / 384) + 257 = z0 := by omega
    have hne := bne_iff_ne.mp (List.all_eq_true.mp checkF6_sieve (z0 / 384) (List.mem_range.mpr hklt))
    rw [heq] at hne
    exact hne (Nat.mod_eq_zero_of_dvd hpd)
  · have h128a : 128 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have h128m : a % 128 = 0 := Nat.mod_eq_zero_of_dvd h128a
    by_cases h256 : a % 256 = 128
    · have hF7 : 2 ^ 128 + 1 ∣ 2 ^ a + 1 :=
        hsub_ferm 7 (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; exact h128a)
          (by rw [show (2 : ℕ) ^ 8 = 256 by norm_num, show (2 : ℕ) ^ 7 = 128 by norm_num]; exact h256)
      obtain ⟨p, hp, hpd, hpm3⟩ := exists_prime_mod3_eq2_dvd (m := 2 ^ 128 + 1) (h2pow_mod3 6)
      have hpz : p = z0 := hfermat p hp (dvd_trans hpd hF7) hpm3
      rw [hpz] at hpd
      have h256z : 256 ∣ z0 - 1 := by
        simpa using two_pow_succ_dvd_sub_one (k := 7) hz0p hz0ne2
          (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; exact h128a) hz0dvd
      have h256zm : (z0 - 1) % 256 = 0 := Nat.mod_eq_zero_of_dvd h256z
      have hzmod : z0 % 768 = 257 := by omega
      by_contra hlt
      push Not at hlt
      have hklt : z0 / 768 < 86 := by omega
      have heq : 768 * (z0 / 768) + 257 = z0 := by omega
      have hne := bne_iff_ne.mp (List.all_eq_true.mp checkF7_sieve (z0 / 768) (List.mem_range.mpr hklt))
      rw [heq] at hne
      exact hne (Nat.mod_eq_zero_of_dvd hpd)
    · have h256a : 256 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      have h256m : a % 256 = 0 := Nat.mod_eq_zero_of_dvd h256a
      by_cases h512 : a % 512 = 256
      · have hF8 : 2 ^ 256 + 1 ∣ 2 ^ a + 1 :=
          hsub_ferm 8 (by rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact h256a)
            (by rw [show (2 : ℕ) ^ 9 = 512 by norm_num, show (2 : ℕ) ^ 8 = 256 by norm_num]; exact h512)
        obtain ⟨p, hp, hpd, hpm3⟩ := exists_prime_mod3_eq2_dvd (m := 2 ^ 256 + 1) (h2pow_mod3 7)
        have hpz : p = z0 := hfermat p hp (dvd_trans hpd hF8) hpm3
        rw [hpz] at hpd
        have h512z : 512 ∣ z0 - 1 := by
          simpa using two_pow_succ_dvd_sub_one (k := 8) hz0p hz0ne2
            (by rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact h256a) hz0dvd
        have h512zm : (z0 - 1) % 512 = 0 := Nat.mod_eq_zero_of_dvd h512z
        have hzmod : z0 % 1536 = 1025 := by omega
        by_contra hlt
        push Not at hlt
        have hklt : z0 / 1536 < 43 := by omega
        have heq : 1536 * (z0 / 1536) + 1025 = z0 := by omega
        have hne := bne_iff_ne.mp (List.all_eq_true.mp checkF8_sieve (z0 / 1536) (List.mem_range.mpr hklt))
        rw [heq] at hne
        exact hne (Nat.mod_eq_zero_of_dvd hpd)
      · have h512a : 512 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
        have h512m : a % 512 = 0 := Nat.mod_eq_zero_of_dvd h512a
        by_cases h1024 : a % 1024 = 512
        · have hF9_raw :=
            hsub_ferm 9 (by rw [show (2 : ℕ) ^ 9 = 512 by norm_num]; exact h512a)
              (by rw [show (2 : ℕ) ^ 10 = 1024 by norm_num, show (2 : ℕ) ^ 9 = 512 by norm_num]; exact h1024)
          have hF9 : 2 ^ 512 + 1 ∣ 2 ^ a + 1 := by
            rwa [show (2 : ℕ) ^ 9 = 512 by norm_num] at hF9_raw
          have heq := hfermat 2424833 prime_2424833 (dvd_trans f9_2424833_dvd hF9) (by norm_num)
          rw [← heq]; norm_num
        · have h1024a : 1024 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
          have h1024m : a % 1024 = 0 := Nat.mod_eq_zero_of_dvd h1024a
          by_cases h2048 : a % 2048 = 1024
          · have hF10_raw :=
              hsub_ferm 10 (by rw [show (2 : ℕ) ^ 10 = 1024 by norm_num]; exact h1024a)
                (by rw [show (2 : ℕ) ^ 11 = 2048 by norm_num, show (2 : ℕ) ^ 10 = 1024 by norm_num]; exact h2048)
            have hF10 : 2 ^ 1024 + 1 ∣ 2 ^ a + 1 := by
              rwa [show (2 : ℕ) ^ 10 = 1024 by norm_num] at hF10_raw
            have heq := hfermat 45592577 prime_45592577 (dvd_trans f10_45592577_dvd hF10) (by norm_num)
            rw [← heq]; norm_num
          · have h8192a : 8192 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
            have h16384z : 16384 ∣ z0 - 1 := by
              have h := two_pow_succ_dvd_sub_one (k := 13) hz0p hz0ne2
                (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; exact h8192a) hz0dvd
              rwa [show (2 : ℕ) ^ 14 = 16384 by norm_num] at h
            have h16384zm : (z0 - 1) % 16384 = 0 := Nat.mod_eq_zero_of_dvd h16384z
            have hzmod : z0 % 49152 = 16385 := by omega
            by_contra hlt
            push Not at hlt
            have hz_eq : z0 = 16385 := by omega
            rw [hz_eq] at hz0p
            exact not_prime_of_mul (a := 5) (b := 3277) (by norm_num) (by norm_num) (by norm_num) hz0p

/- ### 12. Finite witness tables & verified 3-step prime-chain elimination (pure kernel Bool) -/

private def primesLe281 : List ℕ := [
  5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281
]

private lemma passes_primesLe281 {p : ℕ} (hp : p.Prime) (hlo : 16000 ≤ p) :
    primesLe281.all (fun d => p % d != 0) = true := by
  have hbd : primesLe281.all (fun d => Nat.ble 2 d && Nat.ble d 281) = true := by decide
  rw [List.all_eq_true]
  intro d hd
  have h1 := List.all_eq_true.mp hbd d hd
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  rw [bne_iff_ne]
  intro h0
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

private def isBadBool (allow7933 : Bool) (r : ℕ) : Bool :=
  (r != 2) && (r != 31) &&
    (Nat.blt r 152 ||
     (r == 433) || (r == 991) || (r == 1213) || (r == 1783) ||
     (r == 8191) || (!allow7933 && (r == 7933)) ||
     ((r % 3 == 2) && !(((r - 1) % 32 == 0) && Nat.ble 15292 r)))

private def isStepOkBool (w q : ℕ) : Bool :=
  Nat.blt 2 q && (q != 5) && (q != 19) && (q != 223) &&
    (q != 607) && (q != 3967) && (q != 7933) && (q != 16381) &&
    (q != w) && !((q % 3 == 2) && ((q - 1) % 32 == 0) && Nat.ble 15292 q)

private def validWitness (w : ℕ) (isOdd : Bool) (c : List ℕ) : Bool :=
  let val0 := if isOdd then w + 1 else w * w + 1
  match c with
  | [q] =>
    List.elem q primeTable && (val0 % q == 0) && isBadBool true q
  | [q1, q2] =>
    List.elem q1 primeTable && List.elem q2 primeTable &&
    (val0 % q1 == 0) && isStepOkBool w q1 &&
    ((q1 + 1) % q2 == 0) && isBadBool false q2
  | [q1, q2, q3] =>
    List.elem q1 primeTable && List.elem q2 primeTable && List.elem q3 primeTable &&
    (val0 % q1 == 0) && isStepOkBool w q1 &&
    ((q1 + 1) % q2 == 0) && isStepOkBool w q2 &&
    ((q2 + 1) % q3 == 0) && isBadBool false q3
  | _ => false

private def oddWitnessList : List (ℕ × List ℕ) := [
  (16651, [23]),
  (16879, [5]),
  (17137, [11]),
  (17449, [5]),
  (17989, [5]),
  (18121, [13]),
  (18217, [9109, 5]),
  (18397, [9199, 5]),
  (18457, [11]),
  (18637, [9319, 5]),
  (18787, [7]),
  (18859, [5]),
  (19231, [601, 7]),
  (19477, [9739, 5]),
  (19699, [5]),
  (19867, [4967]),
  (20047, [7]),
  (20089, [5]),
  (20407, [2551, 11]),
  (20509, [5]),
  (20641, [10321, 13]),
  (21031, [11]),
  (21169, [5]),
  (21481, [23]),
  (21787, [13]),
  (21859, [5]),
  (22051, [37]),
  (22147, [7]),
  (22921, [73]),
  (23581, [13]),
  (23827, [7]),
  (23869, [5]),
  (23929, [5]),
  (24517, [13]),
  (24631, [3079, 5]),
  (24697, [53]),
  (24709, [5]),
  (24799, [5]),
  (25171, [7]),
  (25447, [3181, 37]),
  (25579, [5]),
  (26029, [5]),
  (26161, [103]),
  (26539, [5]),
  (26701, [13]),
  (27109, [5]),
  (27271, [7]),
  (27529, [5]),
  (27919, [5]),
  (28027, [7]),
  (28057, [14029, 5]),
  (28219, [5]),
  (28411, [7103]),
  (29269, [5]),
  (29671, [3709, 5]),
  (30109, [5]),
  (30169, [5]),
  (30577, [15289, 5]),
  (30631, [7]),
  (30649, [5]),
  (31387, [7]),
  (31657, [11]),
  (31771, [13]),
  (31957, [19]),
  (32587, [8147]),
  (32839, [5]),
  (34057, [17029, 5]),
  (34369, [5]),
  (34747, [7]),
  (34849, [5]),
  (35149, [5]),
  (36241, [18121, 13]),
  (36307, [29]),
  (36571, [41]),
  (36781, [53]),
  (36847, [7]),
  (37957, [18979, 5]),
  (38167, [13]),
  (38377, [619, 5])
]

private def even2WitnessList : List (ℕ × List ℕ) := [
  (16087, [5]),
  (16249, [37]),
  (16267, [5]),
  (16417, [5]),
  (16519, [136438681, 68219341, 37]),
  (16729, [139929721, 2256931, 564233]),
  (16981, [144177181, 157, 79]),
  (17107, [5]),
  (17257, [5]),
  (17491, [10321, 13]),
  (18049, [13]),
  (18661, [73]),
  (18679, [17]),
  (18979, [2381]),
  (19141, [13]),
  (19417, [5]),
  (19489, [197]),
  (19609, [13]),
  (20107, [5]),
  (20347, [5]),
  (20611, [1217]),
  (20809, [11969]),
  (20947, [5]),
  (21187, [5]),
  (21397, [5]),
  (21559, [13]),
  (21589, [233042461, 116521231, 7282577]),
  (21799, [37]),
  (21817, [5]),
  (22027, [5]),
  (22111, [373, 11]),
  (22447, [5]),
  (22531, [797]),
  (22669, [197]),
  (22717, [5]),
  (22741, [457, 229, 5]),
  (22777, [5]),
  (22807, [5]),
  (23071, [266135521, 181, 7]),
  (23431, [13]),
  (23497, [5]),
  (23677, [5]),
  (23767, [5]),
  (23857, [5]),
  (24097, [5]),
  (24169, [29]),
  (24379, [10861, 5431, 7]),
  (24391, [17]),
  (24841, [17]),
  (24979, [311975221, 13]),
  (25111, [13]),
  (25189, [13]),
  (25609, [61]),
  (25621, [328217821, 2671, 167]),
  (26119, [61]),
  (26227, [5]),
  (26407, [5]),
  (26431, [17]),
  (26479, [2609]),
  (26557, [5]),
  (26641, [41]),
  (26959, [194017, 11]),
  (27067, [5]),
  (27091, [366961141, 183480571, 11]),
  (27259, [371526541, 4603, 1151]),
  (27337, [5]),
  (27487, [5]),
  (27691, [383395741, 191697871, 11981117]),
  (27751, [385059001, 47881, 89]),
  (27817, [5]),
  (27961, [17]),
  (27967, [5]),
  (28351, [73]),
  (28387, [5]),
  (28447, [5]),
  (28549, [407522701, 139]),
  (28597, [5]),
  (28621, [13]),
  (28687, [5]),
  (28729, [412677721, 206338861, 37]),
  (28927, [5]),
  (29077, [5]),
  (29347, [5]),
  (29527, [5]),
  (29599, [2749, 5]),
  (29611, [41]),
  (29641, [193, 97]),
  (29917, [5]),
  (30187, [5]),
  (30319, [459620881, 7]),
  (30367, [5]),
  (30469, [464179981, 7]),
  (30529, [13]),
  (30781, [29]),
  (30841, [13]),
  (30859, [17]),
  (30931, [29]),
  (31069, [41]),
  (31249, [3533]),
  (31267, [5]),
  (31327, [5]),
  (31699, [13]),
  (32191, [929]),
  (32647, [5]),
  (32749, [536248501, 856627, 647]),
  (33151, [5197, 23]),
  (33181, [13]),
  (33301, [13]),
  (33349, [556077901, 19]),
  (33487, [5]),
  (33529, [41]),
  (33577, [5]),
  (33769, [13]),
  (33871, [573622321, 7]),
  (33967, [5]),
  (33997, [5]),
  (34141, [113]),
  (34261, [29]),
  (34501, [677]),
  (34537, [5]),
  (34729, [293]),
  (34939, [13]),
  (35059, [149]),
  (35311, [623433361, 311716681, 2297]),
  (35671, [197]),
  (35677, [5]),
  (35797, [5]),
  (36037, [5]),
  (36469, [17]),
  (36709, [673775341, 43]),
  (36739, [937, 7]),
  (37159, [13]),
  (37507, [5]),
  (37567, [5]),
  (37861, [13]),
  (38281, [732717481, 7]),
  (38299, [1061])
]

private def checkSlice (start len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let w := 16003 + 6 * (start + i)
    let w2 := 2 * w - 1
    if primesLe281.all (fun d => (w % d != 0) && (w2 % d != 0)) then
      let r1 := mpow 7933 11 w 1983
      if r1 == 7932 then oddWitnessList.any (fun e => e.1 == w)
      else if (r1 * r1) % 7933 == 7932 then even2WitnessList.any (fun e => e.1 == w)
      else true
    else true

set_option maxRecDepth 20000 in
private lemma checkSlice_0 : checkSlice 0 1000 = true := by decide

set_option maxRecDepth 20000 in
private lemma checkSlice_1 : checkSlice 1000 1000 = true := by decide

set_option maxRecDepth 20000 in
private lemma checkSlice_2 : checkSlice 2000 1000 = true := by decide

set_option maxRecDepth 20000 in
private lemma checkSlice_3 : checkSlice 3000 783 = true := by decide

set_option maxRecDepth 20000 in
private lemma oddWitnessList_valid :
    oddWitnessList.all (fun e => validWitness e.1 true e.2) = true := by decide

set_option maxRecDepth 20000 in
private lemma even2WitnessList_valid :
    even2WitnessList.all (fun e => validWitness e.1 false e.2) = true := by decide

private lemma find_witness_in_range {w e : ℕ}
    (hwp : w.Prime) (hwm1 : w % 3 = 1) (hw_lo : 16000 ≤ w) (hw_hi : w ≤ 38699)
    (h2w : (2 * w - 1).Prime) (hn4 : ¬ 4 ∣ e) (h7933 : 7933 ∣ 1 + w ^ e) :
    (∃ c, w + 1 ∣ 1 + w ^ e ∧ validWitness w true c = true) ∨
    (∃ c, w * w + 1 ∣ 1 + w ^ e ∧ validWitness w false c = true) := by
  have hw_odd : w % 2 = 1 := by
    obtain ⟨m, hm⟩ := hwp.odd_of_ne_two (by omega)
    omega
  set idx := (w - 16003) / 6
  have hw_idx : 16003 + 6 * idx = w := by omega
  have hidx_lt : idx < 3783 := by omega
  have hpass_both : primesLe281.all (fun d => (w % d != 0) && ((2 * w - 1) % d != 0)) = true := by
    have h1 := passes_primesLe281 hwp hw_lo
    have h2 := passes_primesLe281 h2w (by omega)
    rw [List.all_eq_true]
    intro d hd
    rw [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mp h1 d hd, List.all_eq_true.mp h2 d hd⟩
  have hchk_elem :
      (if mpow 7933 11 w 1983 == 7932 then oddWitnessList.any (fun e => e.1 == w)
       else if (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 == 7932 then
         even2WitnessList.any (fun e => e.1 == w)
       else true) = true := by
    have extract : ∀ start len : ℕ, checkSlice start len = true → start ≤ idx → idx < start + len →
        (if primesLe281.all (fun d => (w % d != 0) && ((2 * w - 1) % d != 0)) then
          if mpow 7933 11 w 1983 == 7932 then oddWitnessList.any (fun e => e.1 == w)
          else if (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 == 7932 then
            even2WitnessList.any (fun e => e.1 == w)
          else true
        else true) = true := by
      intro start len hs hlo hhi
      unfold checkSlice at hs
      have hmem := List.all_eq_true.mp hs (idx - start) (List.mem_range.mpr (by omega))
      have heq : 16003 + 6 * (start + (idx - start)) = w := by omega
      rw [heq] at hmem
      exact hmem
    have hres :
        (if primesLe281.all (fun d => (w % d != 0) && ((2 * w - 1) % d != 0)) then
          if mpow 7933 11 w 1983 == 7932 then oddWitnessList.any (fun e => e.1 == w)
          else if (mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 == 7932 then
            even2WitnessList.any (fun e => e.1 == w)
          else true
        else true) = true := by
      by_cases h0 : idx < 1000
      · exact extract 0 1000 checkSlice_0 (by omega) (by omega)
      · by_cases h1 : idx < 2000
        · exact extract 1000 1000 checkSlice_1 (by omega) (by omega)
        · by_cases h2 : idx < 3000
          · exact extract 2000 1000 checkSlice_2 (by omega) (by omega)
          · exact extract 3000 783 checkSlice_3 (by omega) (by omega)
    rw [hpass_both, if_pos rfl] at hres
    exact hres
  rcases zmod_7933_pow_neg_one hwp (by omega) h7933 hn4 with
    ⟨_, hmp1983, hdiv_w1⟩ | ⟨_, _, _, hmp3966, hdiv_w2⟩
  · left
    have h1 : (mpow 7933 11 w 1983 == 7932) = true := beq_iff_eq.mpr hmp1983
    rw [if_pos h1] at hchk_elem
    obtain ⟨pair, hp_mem, hp_eq⟩ := List.any_eq_true.mp hchk_elem
    have heq : pair.1 = w := beq_iff_eq.mp hp_eq
    have hval := List.all_eq_true.mp oddWitnessList_valid pair hp_mem
    rw [heq] at hval
    exact ⟨pair.2, hdiv_w1, hval⟩
  · right
    have hne1983 : mpow 7933 11 w 1983 ≠ 7932 := by
      intro h1983
      rw [h1983] at hmp3966
      norm_num at hmp3966
    have hne_b : ¬ ((mpow 7933 11 w 1983 == 7932) = true) := fun h => hne1983 (beq_iff_eq.mp h)
    have heq_b : ((mpow 7933 11 w 1983 * mpow 7933 11 w 1983) % 7933 == 7932) = true :=
      beq_iff_eq.mpr hmp3966
    rw [if_neg hne_b, if_pos heq_b] at hchk_elem
    obtain ⟨pair, hp_mem, hp_eq⟩ := List.any_eq_true.mp hchk_elem
    have heq : pair.1 = w := beq_iff_eq.mp hp_eq
    have hval := List.all_eq_true.mp even2WitnessList_valid pair hp_mem
    rw [heq] at hval
    exact ⟨pair.2, by simpa [sq] using hdiv_w2, hval⟩

private lemma contra_of_validWitness_clean {n z0 w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hEqS : S = {3967, z0, w}) (hz0m3 : z0 % 3 = 2) (hz0_15292 : 15292 ≤ z0) (hz0_32 : 32 ∣ z0 - 1)
    (hw_16000 : 16000 ≤ w) (hwS : w ∈ S) (h16381NS : 16381 ∉ S)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (n433 : ¬ 433 ∣ n) (n991 : ¬ 991 ∣ n) (n1213 : ¬ 1213 ∣ n) (n1783 : ¬ 1783 ∣ n)
    (h5pf : 5 ∈ n.primeFactors) (h19pf : 19 ∈ n.primeFactors) (h223pf : 223 ∈ n.primeFactors)
    (h607pf : 607 ∈ n.primeFactors) (h16381pf : 16381 ∈ n.primeFactors) (hwpf : w ∈ n.primeFactors)
    (hf3 : n.factorization 3 = 1) (hf5 : n.factorization 5 = 1) (hf7 : n.factorization 7 = 1)
    (hf19 : n.factorization 19 = 1) (hf223 : n.factorization 223 = 1) (hf607 : n.factorization 607 = 1)
    (e7933 : n.factorization 7933 = 1) (e8191 : n.factorization 8191 = 1)
    (hv16381 : n.factorization 16381 = 1)
    (hwdvd7933 : 7933 ∣ 1 + w ^ n.factorization w)
    (huniq2 : ∀ z ∈ S, z % 3 = 2 → z = z0)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1)
    {isOdd : Bool} {c : List ℕ}
    (hval0 : (if isOdd then w + 1 else w * w + 1) ∣ 1 + w ^ n.factorization w)
    (hvalid : validWitness w isOdd c = true) : False := by
  have hbad_contra : ∀ (src r : ℕ) (allow7933 : Bool),
      src ∈ n.primeFactors → src ≠ 5 → src ≠ 19 → src ≠ 223 → src ≠ 607 → src ≠ 16381 →
      (allow7933 = false → src ≠ w) →
      r.Prime → r ∣ 1 + src ^ n.factorization src →
      isBadBool allow7933 r = true → False := by
    intro src r allow7933 hsrc_pf hs5 hs19 hs223 hs607 hs16381 hsw hrp hrdvd hbad
    simp only [isBadBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Nat.blt_eq, beq_iff_eq, bne_iff_ne] at hbad
    obtain ⟨⟨hr2, hr31⟩, hcases⟩ := hbad
    have hrpf := dvd_n_of_dvd_shift hn hsrc_pf hrp hr2 hrdvd
    have hrd_n : r ∣ n := Nat.dvd_of_mem_primeFactors hrpf
    rcases hcases with ((((((hlt152 | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨ha79, rfl⟩) | ⟨hrm2, hnotz⟩
    · rcases hsmall r hrp hrd_n hlt152 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr2 rfl
      · exact hs5 (simple_unique_supplier hn prime_3 (by norm_num) hf3 hsrc_pf h5pf hrdvd (by rw [hf5]; norm_num))
      · exact hs19 (simple_unique_supplier hn prime_5 (by norm_num) hf5 hsrc_pf h19pf hrdvd (by rw [hf19]; norm_num))
      · exact hs223 (simple_unique_supplier hn prime_7 (by norm_num) hf7 hsrc_pf h223pf hrdvd (by rw [hf223]; norm_num))
      · exact hs607 (simple_unique_supplier hn prime_19 (by norm_num) hf19 hsrc_pf h607pf hrdvd (by rw [hf607]; norm_num))
      · exact hr31 rfl
    · exact n433 hrd_n
    · exact n991 hrd_n
    · exact n1213 hrd_n
    · exact n1783 hrd_n
    · exact hs16381 (simple_unique_supplier hn prime_8191 (by norm_num) e8191 hsrc_pf h16381pf hrdvd (by rw [hv16381]; norm_num))
    · exact hsw ha79 (simple_unique_supplier hn prime_7933 (by norm_num) e7933 hsrc_pf hwpf hrdvd hwdvd7933)
    · have hrNS : r ∉ S := by
        intro hrS
        have heq : r = z0 := huniq2 r hrS hrm2
        rw [heq] at hnotz
        have h32m : ((z0 - 1) % 32 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hz0_32)
        have h15m : Nat.ble 15292 z0 = true := Nat.ble_eq.mpr hz0_15292
        rw [h32m, h15m] at hnotz
        exact Bool.noConfusion hnotz
      have hfr : n.factorization r = 1 := hsimple r hrpf hr2 hrNS
      by_cases hr5 : r = 5
      · subst hr5
        exact hs19 (simple_unique_supplier hn prime_5 (by norm_num) hf5 hsrc_pf h19pf hrdvd (by rw [hf19]; norm_num))
      · have h3r : 3 ∣ 1 + r ^ n.factorization r := by
          rw [hfr, pow_one]
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hrm2])
        exact hr5 (simple_unique_supplier hn prime_3 (by norm_num) hf3 hrpf h5pf h3r (by rw [hf5]; norm_num))
  have hstep_ok : ∀ (q : ℕ), q ∈ n.primeFactors → isStepOkBool w q = true →
      q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 16381 ∧ q ≠ w ∧ n.factorization q = 1 := by
    intro q hqpf hok
    simp only [isStepOkBool, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, bne_iff_ne] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq2, hq5⟩, hq19⟩, hq223⟩, hq607⟩, hq3967⟩, _hq7933⟩, hq16381⟩, hqw⟩, hnotz⟩ := hok
    have hqNS : q ∉ S := by
      intro hqS
      rw [hEqS] at hqS
      rcases Finset.mem_insert.mp hqS with rfl | hq'
      · exact hq3967 rfl
      · rcases Finset.mem_insert.mp hq' with hqz | hq''
        · rw [hqz] at hnotz
          have hm3 : (z0 % 3 == 2) = true := beq_iff_eq.mpr hz0m3
          have h32m : ((z0 - 1) % 32 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hz0_32)
          have h15m : Nat.ble 15292 z0 = true := Nat.ble_eq.mpr hz0_15292
          rw [hm3, h32m, h15m] at hnotz
          exact Bool.noConfusion hnotz
        · exact hqw (Finset.mem_singleton.mp hq'')
    exact ⟨hq5, hq19, hq223, hq607, hq16381, hqw, hsimple q hqpf (ne_of_gt hq2) hqNS⟩
  have hw_ne5 : w ≠ 5 := ne_of_gt (lt_of_lt_of_le (by norm_num) hw_16000)
  have hw_ne19 : w ≠ 19 := ne_of_gt (lt_of_lt_of_le (by norm_num) hw_16000)
  have hw_ne223 : w ≠ 223 := ne_of_gt (lt_of_lt_of_le (by norm_num) hw_16000)
  have hw_ne607 : w ≠ 607 := ne_of_gt (lt_of_lt_of_le (by norm_num) hw_16000)
  have hw_ne16381 : w ≠ 16381 := fun h => h16381NS (h ▸ hwS)
  match c with
  | [q] =>
    simp only [validWitness, Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨hqT, hqd⟩, hbad⟩ := hvalid
    have hqp : q.Prime := primeTable_all_prime q (List.mem_of_elem_eq_true hqT)
    have hq_dvd : q ∣ 1 + w ^ n.factorization w := dvd_trans (Nat.dvd_of_mod_eq_zero hqd) hval0
    exact hbad_contra w q true hwpf hw_ne5 hw_ne19 hw_ne223 hw_ne607 hw_ne16381
      (fun h => Bool.noConfusion h) hqp hq_dvd hbad
  | [q1, q2] =>
    simp only [validWitness, Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨⟨⟨hq1T, hq2T⟩, hq1d⟩, hok1⟩, hq2d⟩, hbad2⟩ := hvalid
    have hq1p : q1.Prime := primeTable_all_prime q1 (List.mem_of_elem_eq_true hq1T)
    have hq2p : q2.Prime := primeTable_all_prime q2 (List.mem_of_elem_eq_true hq2T)
    have hq1_gt2 : 2 < q1 := by
      simp only [isStepOkBool, Bool.and_eq_true, Nat.blt_eq] at hok1
      exact hok1.1.1.1.1.1.1.1.1.1
    have hq1_pf : q1 ∈ n.primeFactors :=
      dvd_n_of_dvd_shift hn hwpf hq1p (ne_of_gt hq1_gt2) (dvd_trans (Nat.dvd_of_mod_eq_zero hq1d) hval0)
    obtain ⟨h1_5, h1_19, h1_223, h1_607, h1_16381, h1_w, h1_f⟩ := hstep_ok q1 hq1_pf hok1
    have hq2_dvd : q2 ∣ 1 + q1 ^ n.factorization q1 := by
      rw [h1_f, pow_one, add_comm]; exact Nat.dvd_of_mod_eq_zero hq2d
    exact hbad_contra q1 q2 false hq1_pf h1_5 h1_19 h1_223 h1_607 h1_16381
      (fun _ => h1_w) hq2p hq2_dvd hbad2
  | [q1, q2, q3] =>
    simp only [validWitness, Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq1T, hq2T⟩, hq3T⟩, hq1d⟩, hok1⟩, hq2d⟩, hok2⟩, hq3d⟩, hbad3⟩ := hvalid
    have hq1p : q1.Prime := primeTable_all_prime q1 (List.mem_of_elem_eq_true hq1T)
    have hq2p : q2.Prime := primeTable_all_prime q2 (List.mem_of_elem_eq_true hq2T)
    have hq3p : q3.Prime := primeTable_all_prime q3 (List.mem_of_elem_eq_true hq3T)
    have hq1_gt2 : 2 < q1 := by
      simp only [isStepOkBool, Bool.and_eq_true, Nat.blt_eq] at hok1
      exact hok1.1.1.1.1.1.1.1.1.1
    have hq2_gt2 : 2 < q2 := by
      simp only [isStepOkBool, Bool.and_eq_true, Nat.blt_eq] at hok2
      exact hok2.1.1.1.1.1.1.1.1.1
    have hq1_pf : q1 ∈ n.primeFactors :=
      dvd_n_of_dvd_shift hn hwpf hq1p (ne_of_gt hq1_gt2) (dvd_trans (Nat.dvd_of_mod_eq_zero hq1d) hval0)
    obtain ⟨_, _, _, _, _, _, h1_f⟩ := hstep_ok q1 hq1_pf hok1
    have hq2_pf : q2 ∈ n.primeFactors :=
      dvd_n_of_dvd_shift hn hq1_pf hq2p (ne_of_gt hq2_gt2)
        (by rw [h1_f, pow_one, add_comm]; exact Nat.dvd_of_mod_eq_zero hq2d)
    obtain ⟨h2_5, h2_19, h2_223, h2_607, h2_16381, h2_w, h2_f⟩ := hstep_ok q2 hq2_pf hok2
    have hq3_dvd : q3 ∣ 1 + q2 ^ n.factorization q2 := by
      rw [h2_f, pow_one, add_comm]; exact Nat.dvd_of_mod_eq_zero hq3d
    exact hbad_contra q2 q3 false hq2_pf h2_5 h2_19 h2_223 h2_607 h2_16381
      (fun _ => h2_w) hq3p hq3_dvd hbad3
  | [] => simp [validWitness] at hvalid
  | _ :: _ :: _ :: _ :: _ => simp [validWitness] at hvalid

/- ### 13. Main complete proof of `OMA.solution` (`H4.R1.H1`) -/

set_option maxHeartbeats 1200000 in
theorem main_solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1.H1 := by
  classical
  refine ⟨64, ?_⟩
  intro n
  dsimp only
  intro hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
    n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
    hcard2 hprod3967 hlarge3967 hrep7933 hsimp8191 hcard_eq3 hv16381 h16381_dvd hmix
  by_cases ha_le : padicValNat 2 n ≤ 64
  · exact ha_le
  exfalso
  push Not at ha_le
  obtain ⟨z0, w, hEqS, hz0_ne3967, hw_ne3967, hz0_new, hz0m3, hz0dvd, hz0even, hz0_15292,
    hwm1, hw_16000, hwn4, hwdvd7933⟩ := hmix
  obtain ⟨hpos, _hbal⟩ := up_balance_nat hn
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha64 : 64 ≤ n.factorization 2 := by rw [← hfa]; exact Nat.le_of_lt ha_le
  have hEqE : S.erase 3967 = {z0, w} := by
    rw [hEqS]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hz0_ne3967, Or.inr (Or.inl rfl)⟩
      · exact ⟨hw_ne3967, Or.inr (Or.inr rfl)⟩
  have hz0S : z0 ∈ S := by rw [hEqS]; simp
  have hwS : w ∈ S := by rw [hEqS]; simp
  have hother15292 : ∀ x ∈ S.erase 3967, 15292 ≤ x := by
    intro x hx
    rw [hEqE] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hz0_15292
    · rw [Finset.mem_singleton.mp hx']; exact le_trans (by norm_num) hw_16000
  have hother7756 : ∀ x ∈ S.erase 3967, 7756 ≤ x := fun x hx =>
    le_trans (by norm_num) (hother15292 x hx)
  have hS_prime : ∀ x ∈ S, x.Prime ∧ 3967 ≤ x := by
    intro x hx
    have hp := ((hS x).mp hx).1
    by_cases h : x = 3967
    · exact ⟨hp, h ▸ le_rfl⟩
    · exact ⟨hp, le_trans (by norm_num) (hother15292 x (Finset.mem_erase.mpr ⟨h, hx⟩))⟩
  have hwp : w.Prime := (hS_prime w hwS).1
  have hz0p : z0.Prime := (hS_prime z0 hz0S).1
  have hsimple_of_notS : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hpNS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : n.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hpNS ((hS p).mpr ⟨hpp, hp2, (pow_dvd_pow p hge2).trans (Nat.ordProj_dvd n p)⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
  have hsmall_notS : ∀ p : ℕ, p < 3967 → p ∉ S := fun p hp hpS =>
    Nat.not_le_of_gt hp (hS_prime p hpS).2
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (lt_of_lt_of_le (by norm_num : 0 < 64) ha64).ne', hpos.ne'⟩
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_3, h3, hpos.ne'⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_5, h5, hpos.ne'⟩
  have h7pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_7, h7, hpos.ne'⟩
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_19, h19, hpos.ne'⟩
  have h31pf : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_31, h31, hpos.ne'⟩
  have h223pf : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_223, h223, hpos.ne'⟩
  have h607pf : 607 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_607, h607, hpos.ne'⟩
  have h7933pf : 7933 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_7933, Nat.dvd_of_factorization_pos (by rw [e7933]; exact one_ne_zero), hpos.ne'⟩
  have h8191pf : 8191 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_8191, Nat.dvd_of_factorization_pos (by rw [e8191]; exact one_ne_zero), hpos.ne'⟩
  have h16381pf : 16381 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_16381, h16381_dvd, hpos.ne'⟩
  have hf3 : n.factorization 3 = 1 := hsimple_of_notS 3 h3pf (by norm_num) (hsmall_notS 3 (by norm_num))
  have hf5 : n.factorization 5 = 1 := hsimple_of_notS 5 h5pf (by norm_num) (hsmall_notS 5 (by norm_num))
  have hf7 : n.factorization 7 = 1 := hsimple_of_notS 7 h7pf (by norm_num) (hsmall_notS 7 (by norm_num))
  have hf19 : n.factorization 19 = 1 := hsimple_of_notS 19 h19pf (by norm_num) (hsmall_notS 19 (by norm_num))
  have hf31 : n.factorization 31 = 1 := hsimple_of_notS 31 h31pf (by norm_num) (hsmall_notS 31 (by norm_num))
  have hf223 : n.factorization 223 = 1 := hsimple_of_notS 223 h223pf (by norm_num) (hsmall_notS 223 (by norm_num))
  have hf607 : n.factorization 607 = 1 := hsimple_of_notS 607 h607pf (by norm_num) (hsmall_notS 607 (by norm_num))
  have h7933NS : 7933 ∉ S := fun h => by
    have hle := (prime_7933.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 7933).mp h).2.2
    rw [e7933] at hle; exact Nat.not_succ_le_self 1 hle
  have h8191NS : 8191 ∉ S := fun h => by
    have hle := (prime_8191.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 8191).mp h).2.2
    rw [e8191] at hle; exact Nat.not_succ_le_self 1 hle
  have h16381NS : 16381 ∉ S := fun h => by
    have hle := (prime_16381.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 16381).mp h).2.2
    rw [hv16381] at hle; exact Nat.not_succ_le_self 1 hle
  have h2NS : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  have hS_sub_pf : S ⊆ n.primeFactors := fun x hx => by
    obtain ⟨hxp, _, hx2⟩ := (hS x).mp hx
    exact Nat.mem_primeFactors.mpr ⟨hxp, (dvd_pow_self x (by norm_num)).trans hx2, hpos.ne'⟩
  have hwpf : w ∈ n.primeFactors := hS_sub_pf hwS
  have huniq2 : ∀ z ∈ S, z % 3 = 2 → z = z0 := by
    intro z hzS hzm
    rw [hEqS] at hzS
    rcases Finset.mem_insert.mp hzS with rfl | hz'
    · norm_num at hzm
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · rfl
      · rw [Finset.mem_singleton.mp hz'', hwm1] at hzm; norm_num at hzm
  -- Step 1: Uniform bound `65537 ≤ z0`
  have hfermat_prime_eq_z0 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ (padicValNat 2 n) + 1 → p % 3 = 2 → p = z0 := by
    intro p hp hpdvd hpm3
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : (2 ^ (padicValNat 2 n) + 1) % 2 = 1 := by
        have hpos_a : 0 < padicValNat 2 n := lt_trans (by norm_num) ha_le
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos_a.ne'
        rw [hk, pow_succ, Nat.add_mod, Nat.mul_mod]
        norm_num
      have h0 : (2 ^ (padicValNat 2 n) + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
      exact absurd (this.symm.trans h0) (by decide)
    have hpf : p ∈ n.primeFactors :=
      dvd_n_of_dvd_shift hn h2pf hp hp2 (by rw [← hfa, add_comm]; exact hpdvd)
    by_cases hpS : p ∈ S
    · exact huniq2 p hpS hpm3
    · have hfp : n.factorization p = 1 := hsimple_of_notS p hpf hp2 hpS
      have hp_ne5 : p ≠ 5 := by
        rintro rfl
        rcases h16 with ⟨t, ht⟩
        have h2a : (2 ^ (padicValNat 2 n) + 1) % 5 = 2 := by
          rw [ht, pow_mul, Nat.add_mod, Nat.pow_mod]
          norm_num
        have h0 : (2 ^ (padicValNat 2 n) + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
        exact absurd (h2a.symm.trans h0) (by decide)
      have h3p : 3 ∣ 1 + p ^ n.factorization p := by
        rw [hfp, pow_one]
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpm3])
      exact absurd (simple_unique_supplier hn prime_3 (by norm_num) hf3 hpf h5pf h3p (by rw [hf5]; norm_num)) hp_ne5
  have hz0_ge65537 : 65537 ≤ z0 := by
    rcases hcase with h64a | ⟨_, _, hpos65, hd128⟩
    · exact z0_ge_65537_of_64 (lt_trans (by norm_num) ha_le) h64a h4096 h8192 hz0p hz0m3 hz0dvd hfermat_prime_eq_z0
    · have h65p : Nat.Prime 65537 := by norm_num
      have h65_ge2 : 2 ≤ n.factorization 65537 := by
        obtain ⟨k, hk⟩ := hd128
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [mul_zero] at hk; rw [hk] at hpos65; exact (Nat.lt_irrefl 0 hpos65).elim
        · have : 128 ≤ 128 * k := Nat.le_mul_of_pos_right 128 hkpos
          rw [← hk] at this; exact le_trans (by norm_num) this
      have h65S : 65537 ∈ S := (hS 65537).mpr ⟨h65p, by norm_num, (h65p.pow_dvd_iff_le_factorization hpos.ne').mpr h65_ge2⟩
      have h65eq : 65537 = z0 := huniq2 65537 h65S (by norm_num)
      exact le_of_eq h65eq
  -- Step 2: Build P and apply packing_base_and_high_bound -> `(2*w - 1).Prime ∧ w ≤ 38699`
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 7933, 8191}
  let Base : Finset ℕ := insert 2 (K0 ∪ S)
  let P : Finset ℕ := n.primeFactors \ Base
  have hBase_sub : Base ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h2pf
    · rcases Finset.mem_union.mp hx' with hxK | hxS
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3pf
        · exact h5pf
        · exact h7pf
        · exact h19pf
        · exact h31pf
        · exact h223pf
        · exact h607pf
        · exact h7933pf
        · exact h8191pf
      · exact hS_sub_pf hxS
  have hdisj_K0S : Disjoint K0 S := by
    rw [Finset.disjoint_left]
    intro x hxK hxS
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsmall_notS 3 (by norm_num) hxS
    · exact hsmall_notS 5 (by norm_num) hxS
    · exact hsmall_notS 7 (by norm_num) hxS
    · exact hsmall_notS 19 (by norm_num) hxS
    · exact hsmall_notS 31 (by norm_num) hxS
    · exact hsmall_notS 223 (by norm_num) hxS
    · exact hsmall_notS 607 (by norm_num) hxS
    · exact h7933NS hxS
    · exact h8191NS hxS
  have h2not_K0S : 2 ∉ K0 ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hK | hS'
    · simp [K0] at hK
    · exact h2NS hS'
  let D : ℚ := ((1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2) *
      ∏ x ∈ S, ((1 + (x : ℚ) ^ n.factorization x) / (x : ℚ) ^ n.factorization x)
  have hD_gt1 : 1 < D := by
    have h2gt : (1 : ℚ) < (1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2 := by
      rw [one_lt_div (pow_pos (by norm_num : (0 : ℚ) < 2) _)]; linarith only []
    have hSge1 : (1 : ℚ) ≤ ∏ x ∈ S, ((1 + (x : ℚ) ^ n.factorization x) / (x : ℚ) ^ n.factorization x) :=
      one_le_prod_rat (fun x hx => by
        have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (hS_prime x hx).1.pos
        rw [one_le_div (pow_pos hxpos _)]; linarith only [])
    dsimp only [D]
    exact one_lt_mul_of_lt_of_le h2gt hSge1
  have hD_le : D ≤ (100000012 / 100000000 : ℚ) :=
    denom_bound ha64 h3967S hcard4 hother7756 (fun x hx =>
      ((hS_prime x hx).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS x).mp hx).2.2)
  have hP_prod : ∏ p ∈ P, ((p : ℚ) + 1) / p = (272665146815773 / 272610164211712 : ℚ) / D := by
    have hfull := up_prod_rat hn
    rw [← Finset.prod_sdiff hBase_sub] at hfull
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
      have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
      have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
      rw [hf1, pow_one, add_comm]
    have hK0_prod : ∏ p ∈ K0, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [K0]
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]
      rw [hf3, hf5, hf7, hf19, hf31, hf223, hf607, e7933, e8191]
      norm_num
    have hBase_prod : ∏ p ∈ Base, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        D * (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [Base]
      rw [Finset.prod_insert h2not_K0S, Finset.prod_union hdisj_K0S, hK0_prod]
      dsimp only [D]
      have h2cast : (((2 : ℕ) : ℚ)) = 2 := by norm_num
      rw [h2cast, mul_assoc, mul_comm (545220328423424 / 272665146815773 : ℚ), ← mul_assoc]
    rw [hP_eq, hBase_prod] at hfull
    have hDne : D ≠ 0 := ne_of_gt (lt_trans zero_lt_one hD_gt1)
    have hres := solve_prod_eq hDne (by norm_num : (545220328423424 / 272665146815773 : ℚ) ≠ 0) hfull
    have hdiv : (2 : ℚ) / (545220328423424 / 272665146815773 : ℚ) =
        (272665146815773 / 272610164211712 : ℚ) := by norm_num
    rw [hdiv] at hres
    exact hres
  have hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    rw [hP_prod]
    exact mul_inv_le_div (by norm_num) (lt_trans zero_lt_one hD_gt1) (by norm_num) hD_le
  have hP_hi : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (272665146815773 / 272610164211712 : ℚ) := by
    rw [hP_prod]
    exact div_le_self (by norm_num) hD_gt1.le
  have h16381P : 16381 ∈ P := by
    refine Finset.mem_sdiff.mpr ⟨h16381pf, ?_⟩
    intro hB
    rcases Finset.mem_insert.mp hB with h | hU
    · norm_num at h
    · rcases Finset.mem_union.mp hU with hK | hS'
      · simp [K0] at hK
      · exact h16381NS hS'
  have hP_full : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
      ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 19 ∣ p + 1 ∧ ¬ 7933 ∣ p + 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := by
    intro p hp
    have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
    have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hpNK0 : p ∉ K0 := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    simp only [K0, Finset.mem_insert, Finset.mem_singleton, not_or] at hpNK0
    have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
    have hno3 : ¬ 3 ∣ p + 1 := fun hd => hpNK0.2.1
      (simple_unique_supplier hn prime_3 (by norm_num) hf3 hp_pf h5pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf5]; norm_num))
    have hno5 : ¬ 5 ∣ p + 1 := fun hd => hpNK0.2.2.2.1
      (simple_unique_supplier hn prime_5 (by norm_num) hf5 hp_pf h19pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf19]; norm_num))
    have hno7 : ¬ 7 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.1
      (simple_unique_supplier hn prime_7 (by norm_num) hf7 hp_pf h223pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf223]; norm_num))
    have hno19 : ¬ 19 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.2.1
      (simple_unique_supplier hn prime_19 (by norm_num) hf19 hp_pf h607pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf607]; norm_num))
    have hno7933 : ¬ 7933 ∣ p + 1 := fun hd => hpNS
      ((simple_unique_supplier hn prime_7933 (by norm_num) e7933 hp_pf hwpf
        (by rw [hf1, pow_one, add_comm]; exact hd) hwdvd7933) ▸ hwS)
    have hmod3 : p % 3 = 1 := by
      have h3nd : ¬ 3 ∣ p := fun h => hpNK0.1 (((Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp h).symm)
      exact mod_three_eq_one_of_not_dvd h3nd hno3
    have hp_le : ((p : ℚ) + 1) / p ≤ 272665146815773 / 272610164211712 := by
      have h1 : ((p : ℚ) + 1) / p = ∏ x ∈ ({p} : Finset ℕ), ((x : ℚ) + 1) / x := by simp
      rw [h1]
      refine (prod_le_prod_of_subset_ge_one (Finset.singleton_subset_iff.mpr hp) (fun x hx => ?_)).trans hP_hi
      have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxp.pos
      rw [one_le_div this]; linarith only []
    have hp_ge4959 : 4959 ≤ p := by
      have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hppos (by norm_num)] at hp_le
      have hq : (4958 : ℚ) < (p : ℚ) := by linarith only [hp_le]
      exact Nat.succ_le_of_lt (by exact_mod_cast hq)
    exact ⟨hpp, hp_ge4959, hmod3, hf1, hno3, hno5, hno7, hno19, hno7933, hpNK0.2.2.2.2.2.2.2.1, hpNK0.2.2.2.2.2.2.2.2⟩
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := fun p hp =>
    let h := hP_full p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  have hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    by_contra hlt
    push Not at hlt
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    rcases hsmall r hrp (Nat.dvd_of_mem_primeFactors hr_pf) (lt_trans hlt (by norm_num)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hpI.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.2.1 hrdvd
    · exact Nat.lt_irrefl 31 hlt
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    by_cases hrB : r ∈ Base
    · rcases Finset.mem_insert.mp hrB with rfl | hrU
      · exact (hr2 rfl).elim
      · rcases Finset.mem_union.mp hrU with hrK | hrS
        · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hpI.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact (hpI.2.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrS))))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hr_pf, hrB⟩)
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_unique_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2
      (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1
      (by rw [(hP_full p₁ hp₁).2.2.2.1, pow_one, add_comm]; exact hd₁)
      (by rw [(hP_full p₂ hp₂).2.2.2.1, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hd
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_sqf_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2 (Finset.mem_sdiff.mp hp).1
      (by rw [(hP_full p hp).2.2.2.1, pow_one, add_comm]; exact hd)
  have hwm2 : w % 3 ≠ 2 := by rw [hwm1]; norm_num
  have h2w_prime : (2 * w - 1).Prime := by
    by_contra hcomp
    have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
      hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
      (Bsingle := ((3 * 16000 : ℚ) / (3 * 16000 - 1)) * ((3 * 65537 : ℚ) / (3 * 65537 - 2))) (by norm_num)
      (fun Fsingle hFsin => by
        have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
          (fBound := fun x => if x % 3 = 2 then (3 * (x : ℚ)) / (3 * (x : ℚ) - 2)
            else (3 * (x : ℚ)) / (3 * (x : ℚ) - 1))
          (fun x hx => by
            rw [hEqE] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨fun h2 => by rw [if_pos h2], fun h1 => by rw [hz0m3] at h1; norm_num at h1⟩
            · rw [Finset.mem_singleton.mp hx']
              exact ⟨fun h2 => (hwm2 h2).elim, fun _ => Or.inr ⟨hcomp, by rw [if_neg hwm2]⟩⟩)
        rw [hEqE, Finset.prod_pair hz0_new, if_pos hz0m3, if_neg hwm2, mul_comm] at hfb
        refine hfb.trans ?_
        have hwq : (16000 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw_16000
        have hz0q : (65537 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0_ge65537
        have h1 : (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) ≤ (3 * 16000 : ℚ) / (3 * 16000 - 1) := by
          rw [div_le_div_iff₀ (by linarith only [hwq]) (by norm_num)]; linarith only [hwq]
        have h2 : (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) ≤ (3 * 65537 : ℚ) / (3 * 65537 - 2) := by
          rw [div_le_div_iff₀ (by linarith only [hz0q]) (by norm_num)]; linarith only [hz0q]
        have hnnz : (0 : ℚ) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) :=
          div_nonneg (by linarith only [hz0q]) (by linarith only [hz0q])
        exact mul_le_mul h1 h2 hnnz (by norm_num))
    linarith only [hP_lo, hpack, chunk_h1_miss_contra]
  have hw_le38699 : w ≤ 38699 := by
    by_contra hbig
    push Not at hbig
    have hw387 : 38700 ≤ w := hbig
    have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
      hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
      (Bsingle := ((3 * 38700 : ℚ) / (3 * 38700 - 4)) * ((3 * 65537 : ℚ) / (3 * 65537 - 2))) (by norm_num)
      (fun Fsingle hFsin => by
        have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
          (fBound := fun x => if x % 3 = 2 then (3 * (x : ℚ)) / (3 * (x : ℚ) - 2)
            else (3 * (x : ℚ)) / (3 * (x : ℚ) - 4))
          (fun x _ => ⟨fun h2 => by rw [if_pos h2], fun h1 => Or.inl (by rw [if_neg (by rw [h1]; norm_num)])⟩)
        rw [hEqE, Finset.prod_pair hz0_new, if_pos hz0m3, if_neg hwm2, mul_comm] at hfb
        refine hfb.trans ?_
        have hwq : (38700 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw387
        have hz0q : (65537 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0_ge65537
        have h1 : (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) ≤ (3 * 38700 : ℚ) / (3 * 38700 - 4) := by
          rw [div_le_div_iff₀ (by linarith only [hwq]) (by norm_num)]; linarith only [hwq]
        have h2 : (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) ≤ (3 * 65537 : ℚ) / (3 * 65537 - 2) := by
          rw [div_le_div_iff₀ (by linarith only [hz0q]) (by norm_num)]; linarith only [hz0q]
        have hnnz : (0 : ℚ) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) :=
          div_nonneg (by linarith only [hz0q]) (by linarith only [hz0q])
        exact mul_le_mul h1 h2 hnnz (by norm_num))
    linarith only [hP_lo, hpack, chunk_h1_bigw_contra]
  -- Step 3: Dispatch via clean-context witness finder and chain killer!
  have hz0_32 : 32 ∣ z0 - 1 := by
    simpa using two_pow_succ_dvd_sub_one (k := 4) hz0p
      (ne_of_gt (lt_of_lt_of_le (by norm_num) hz0_15292)) (by simpa using h16) hz0dvd
  rcases find_witness_in_range hwp hwm1 hw_16000 hw_le38699 h2w_prime hwn4 hwdvd7933 with
    ⟨c, hdiv_w1, hval⟩ | ⟨c, hdiv_w2, hval⟩
  · exact contra_of_validWitness_clean hn hEqS hz0m3 hz0_15292 hz0_32 hw_16000 hwS h16381NS
      hsmall n433 n991 n1213 n1783 h5pf h19pf h223pf h607pf h16381pf hwpf
      hf3 hf5 hf7 hf19 hf223 hf607 e7933 e8191 hv16381 hwdvd7933 huniq2 hsimple_of_notS
      (isOdd := true) (by simpa using hdiv_w1) hval
  · exact contra_of_validWitness_clean hn hEqS hz0m3 hz0_15292 hz0_32 hw_16000 hwS h16381NS
      hsmall n433 n991 n1213 n1783 h5pf h19pf h223pf h607pf h16381pf hwpf
      hf3 hf5 hf7 hf19 hf223 hf607 e7933 e8191 hv16381 hwdvd7933 huniq2 hsimple_of_notS
      (isOdd := false) (by simpa using hdiv_w2) hval

end Erdos1052H4R1H1Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1.H1 :=
  Erdos1052H4R1H1Proof.main_solution
