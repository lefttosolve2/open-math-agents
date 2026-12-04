/-
Erdős Problem #677 — k = 25..28 Unconditional Runge Power-Ratio Bounds (k = 26, 27, 28)
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Unconditional Cube Runge Closures for k = 21 and k = 27 (Ratio R = 8/1 = 2^3)

Completely elementary, self-contained, pure-`ℤ`/`ℕ` formalization in Lean 4.33.1
(zero `Real`, zero `log`, zero prime lists):

1. `k21_ratio_8_1_runge_bound`:
   For all `n < m`, if `8 * ∏ i ∈ Finset.Ioc n (n + 21), i = ∏ i ∈ Finset.Ioc m (m + 21), i`,
   then `n < 51883770` (equivalently `t = n + 11 < 51883781`), proved via the centered cube
   Runge trapping polynomial `Q21 t = 81 * t ^ 7 - 10395 * t ^ 5 + 325017 * t ^ 3 - 2449535 * t`
   (`M21 = 81`) and remainder `R21 t = Q21 t ^ 3 - 81 ^ 3 * P21 t` using exact positive
   Horner-grouped bounds and the linear ratio contradiction `8 * tm < 9 * tn`.
2. `k27_ratio_8_1_runge_bound`:
   For all `n < m`, if `8 * ∏ i ∈ Finset.Ioc n (n + 27), i = ∏ i ∈ Finset.Ioc m (m + 27), i`,
   then `n < 338726921` (equivalently `t = n + 14 < 338726935`), proved via the monic centered
   cube Runge trapping polynomial `Q27 t = t ^ 9 - 273 * t ^ 7 + 22386 * t ^ 5 - 613990 * t ^ 3 + 2772315 * t`
   (`M27 = 1`) and remainder `R27 t = Q27 t ^ 3 - P27 t` using exact positive Horner-grouped
   bounds and the linear ratio contradiction `10 * tm < 11 * tn`.
-/

namespace Erdos677RungeK21K27Unconditional

open Finset

-- =============================================================================
-- SECTION 1: CORE INTERVAL PRODUCT, HORNER STEP, AND INTEGER CUBE SANDWICH
-- =============================================================================

/-- Product of the `k` consecutive positive integers in `Ioc s (s + k)`. -/
private def B (k s : ℕ) : ℕ := ∏ i ∈ Finset.Ioc s (s + k), i

private lemma B_zero (s : ℕ) : B 0 s = 1 := by
  unfold B
  have h : Finset.Ioc s (s + 0) = ∅ := by
    ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [h, Finset.prod_empty]

private lemma B_succ (k s : ℕ) : B (k + 1) s = (s + (k + 1)) * B k s := by
  unfold B
  have h : Finset.Ioc s (s + (k + 1)) = insert (s + (k + 1)) (Finset.Ioc s (s + k)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [h, Finset.prod_insert (by simp only [Finset.mem_Ioc]; omega)]

private lemma horner_step {t T x a : ℤ} (b c : ℤ) (hT : 0 ≤ T) (ht : T ≤ t)
    (hx : a ≤ x) (ha : 0 ≤ a) (hc : c ≤ a * T + b) : c ≤ x * t + b := by
  have h1 : a * T ≤ x * t := by nlinarith
  omega

private lemma int_cube_lt_cube {a b : ℤ} (hab : a < b) : a ^ 3 < b ^ 3 := by
  have h : 4 * (b ^ 3 - a ^ 3) = (b - a) * ((b - a) ^ 2 + 3 * (b + a) ^ 2) := by ring
  have h1 : 0 < b - a := by omega
  have h2 : 0 < (b - a) ^ 2 + 3 * (b + a) ^ 2 := by nlinarith [sq_nonneg (b + a)]
  have h3 : 0 < (b - a) * ((b - a) ^ 2 + 3 * (b + a) ^ 2) := mul_pos h1 h2
  omega

private lemma int_cube_le_cube {a b : ℤ} (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (int_cube_lt_cube hlt)

private lemma int_lt_of_cube_lt {a b : ℤ} (h : a ^ 3 < b ^ 3) : a < b := by
  rcases lt_or_ge a b with hab | hba
  · exact hab
  · exfalso
    exact not_lt.mpr (int_cube_le_cube hba) h

private lemma int_cube_sandwich_unique {a b x : ℤ}
    (ha1 : (a - 1) ^ 3 < x) (ha2 : x < a ^ 3)
    (hb1 : (b - 1) ^ 3 < x) (hb2 : x < b ^ 3) : a = b := by
  have hab : a - 1 < b := int_lt_of_cube_lt (lt_trans ha1 hb2)
  have hba : b - 1 < a := int_lt_of_cube_lt (lt_trans hb1 ha2)
  omega

private lemma int_cube_lower_of_rem {a x r : ℤ} (hid : a ^ 3 - x = r)
    (hgap : 0 < 3 * a ^ 2 - 3 * a + 1 - r) : (a - 1) ^ 3 < x := by
  have hexp : a ^ 3 - (a - 1) ^ 3 = 3 * a ^ 2 - 3 * a + 1 := by ring
  omega

private lemma int_pow_le_pow {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    a ^ d ≤ b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    have ha_pow : 0 ≤ a ^ d := pow_nonneg ha d
    have hb : 0 ≤ b := le_trans ha hab
    nlinarith

private lemma int_pow_lt_pow {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) {d : ℕ} (hd : 1 ≤ d) :
    a ^ d < b ^ d :=
  pow_lt_pow_left₀ hab ha (by omega)

-- =============================================================================
-- SECTION 2: PART 1 -- k = 21, R = 8/1 = 2^3 UNCONDITIONAL CUBE RUNGE BOUND
-- =============================================================================

/-- Centered 21-term product `P21 t = t * ∏_{j=1}^{10} (t^2 - j^2)`. -/
private def P21 (t : ℤ) : ℤ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9) * (t ^ 2 - 16) * (t ^ 2 - 25) *
  (t ^ 2 - 36) * (t ^ 2 - 49) * (t ^ 2 - 64) * (t ^ 2 - 81) * (t ^ 2 - 100)

/-- Centered degree-7 cube Runge trapping polynomial `Q21 t` (`M21 = 81`). -/
private def Q21 (t : ℤ) : ℤ :=
  81 * t ^ 7 - 10395 * t ^ 5 + 325017 * t ^ 3 - 2449535 * t

/-- Centered cube Runge remainder `R21 t = Q21 t ^ 3 - 81 ^ 3 * P21 t`. -/
private def R21 (t : ℤ) : ℤ :=
  510614227431 * t ^ 13 - 84516477361155 * t ^ 11 + 4748664931035102 * t ^ 9 -
  116426502704295630 * t ^ 7 + 1232663508803909259 * t ^ 5 -
  3852299111354453375 * t ^ 3 - 6998115764183040000 * t

private def p21_chunk1 (u : ℤ) : ℤ :=
  (u - 1) * (u - 4) * (u - 9) * (u - 16) * (u - 25)

private def p21_chunk2 (u : ℤ) : ℤ :=
  (u - 36) * (u - 49) * (u - 64) * (u - 81) * (u - 100)

private lemma p21_chunk1_eq (u : ℤ) :
    p21_chunk1 u =
      u ^ 5 - 55 * u ^ 4 + 1023 * u ^ 3 - 7645 * u ^ 2 + 21076 * u - 14400 := by
  unfold p21_chunk1; ring

private lemma p21_chunk2_eq (u : ℤ) :
    p21_chunk2 u =
      u ^ 5 - 330 * u ^ 4 + 42273 * u ^ 3 - 2623720 * u ^ 2 + 78786576 * u - 914457600 := by
  unfold p21_chunk2; ring

private lemma r21_u_id (u : ℤ) :
    u * (81 * u ^ 3 - 10395 * u ^ 2 + 325017 * u - 2449535) ^ 3 -
      81 ^ 3 * (p21_chunk1 u * p21_chunk2 u) =
      510614227431 * u ^ 6 - 84516477361155 * u ^ 5 + 4748664931035102 * u ^ 4 -
        116426502704295630 * u ^ 3 + 1232663508803909259 * u ^ 2 -
        3852299111354453375 * u - 6998115764183040000 := by
  rw [p21_chunk1_eq, p21_chunk2_eq]
  ring

private lemma cube_factor_id_81 (a b c : ℤ) :
    (a * b) ^ 3 - 81 ^ 3 * (a * c) = a * (a ^ 2 * b ^ 3 - 81 ^ 3 * c) := by
  ring

/-- Exact cube Runge identity for `k = 21`: `Q21 t ^ 3 - 81 ^ 3 * P21 t = R21 t`. -/
private lemma P21_runge_id (t : ℤ) : Q21 t ^ 3 - 81 ^ 3 * P21 t = R21 t := by
  have hu := r21_u_id (t ^ 2)
  have hQ : Q21 t =
      t * (81 * (t ^ 2) ^ 3 - 10395 * (t ^ 2) ^ 2 + 325017 * (t ^ 2) - 2449535) := by
    unfold Q21; ring
  have hP : P21 t = t * (p21_chunk1 (t ^ 2) * p21_chunk2 (t ^ 2)) := by
    unfold P21 p21_chunk1 p21_chunk2; ac_rfl
  have hR : R21 t =
      t * (510614227431 * (t ^ 2) ^ 6 - 84516477361155 * (t ^ 2) ^ 5 +
        4748664931035102 * (t ^ 2) ^ 4 - 116426502704295630 * (t ^ 2) ^ 3 +
        1232663508803909259 * (t ^ 2) ^ 2 - 3852299111354453375 * (t ^ 2) -
        6998115764183040000) := by
    unfold R21; ring
  rw [hQ, hP, hR, cube_factor_id_81, hu]

private lemma B_21_eq (n : ℕ) :
    B 21 n =
      (n + 21) * ((n + 20) * ((n + 19) * ((n + 18) * ((n + 17) * ((n + 16) *
      ((n + 15) * ((n + 14) * ((n + 13) * ((n + 12) * ((n + 11) * ((n + 10) *
      ((n + 9) * ((n + 8) * ((n + 7) * ((n + 6) * ((n + 5) * ((n + 4) *
      ((n + 3) * ((n + 2) * (n + 1)))))))))))))))))))) := by
  simp only [B_succ, B_zero, mul_one]

private lemma pair_prod_21 (t : ℤ) :
    (t + 10) * ((t + 9) * ((t + 8) * ((t + 7) * ((t + 6) * ((t + 5) * ((t + 4) *
    ((t + 3) * ((t + 2) * ((t + 1) * (t * ((t - 1) * ((t - 2) * ((t - 3) *
    ((t - 4) * ((t - 5) * ((t - 6) * ((t - 7) * ((t - 8) * ((t - 9) *
    (t - 10)))))))))))))))))))) = P21 t := by
  unfold P21
  have h1 : (t + 1) * (t - 1) = t ^ 2 - 1 := by ring
  have h2 : (t + 2) * (t - 2) = t ^ 2 - 4 := by ring
  have h3 : (t + 3) * (t - 3) = t ^ 2 - 9 := by ring
  have h4 : (t + 4) * (t - 4) = t ^ 2 - 16 := by ring
  have h5 : (t + 5) * (t - 5) = t ^ 2 - 25 := by ring
  have h6 : (t + 6) * (t - 6) = t ^ 2 - 36 := by ring
  have h7 : (t + 7) * (t - 7) = t ^ 2 - 49 := by ring
  have h8 : (t + 8) * (t - 8) = t ^ 2 - 64 := by ring
  have h9 : (t + 9) * (t - 9) = t ^ 2 - 81 := by ring
  have h10 : (t + 10) * (t - 10) = t ^ 2 - 100 := by ring
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10]
  ac_rfl

private lemma B_21_cast (n : ℕ) : ((B 21 n : ℕ) : ℤ) = P21 ((n : ℤ) + 11) := by
  rw [B_21_eq]
  push_cast
  have h21 : (n : ℤ) + 21 = ((n : ℤ) + 11) + 10 := by omega
  have h20 : (n : ℤ) + 20 = ((n : ℤ) + 11) + 9 := by omega
  have h19 : (n : ℤ) + 19 = ((n : ℤ) + 11) + 8 := by omega
  have h18 : (n : ℤ) + 18 = ((n : ℤ) + 11) + 7 := by omega
  have h17 : (n : ℤ) + 17 = ((n : ℤ) + 11) + 6 := by omega
  have h16 : (n : ℤ) + 16 = ((n : ℤ) + 11) + 5 := by omega
  have h15 : (n : ℤ) + 15 = ((n : ℤ) + 11) + 4 := by omega
  have h14 : (n : ℤ) + 14 = ((n : ℤ) + 11) + 3 := by omega
  have h13 : (n : ℤ) + 13 = ((n : ℤ) + 11) + 2 := by omega
  have h12 : (n : ℤ) + 12 = ((n : ℤ) + 11) + 1 := by omega
  have h10 : (n : ℤ) + 10 = ((n : ℤ) + 11) - 1 := by omega
  have h9 : (n : ℤ) + 9 = ((n : ℤ) + 11) - 2 := by omega
  have h8 : (n : ℤ) + 8 = ((n : ℤ) + 11) - 3 := by omega
  have h7 : (n : ℤ) + 7 = ((n : ℤ) + 11) - 4 := by omega
  have h6 : (n : ℤ) + 6 = ((n : ℤ) + 11) - 5 := by omega
  have h5 : (n : ℤ) + 5 = ((n : ℤ) + 11) - 6 := by omega
  have h4 : (n : ℤ) + 4 = ((n : ℤ) + 11) - 7 := by omega
  have h3 : (n : ℤ) + 3 = ((n : ℤ) + 11) - 8 := by omega
  have h2 : (n : ℤ) + 2 = ((n : ℤ) + 11) - 9 := by omega
  have h1 : (n : ℤ) + 1 = ((n : ℤ) + 11) - 10 := by omega
  rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12,
      h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  exact pair_prod_21 ((n : ℤ) + 11)

private lemma Q21_upper_id (t : ℤ) :
    81 * t ^ 7 - Q21 t = t * ((10395 * (t ^ 2) + -325017) * (t ^ 2) + 2449535) := by
  unfold Q21; ring

private lemma Q21_lower_id (t : ℤ) :
    Q21 t - 80 * t ^ 7 =
      t * (((1 * (t ^ 2) + -10395) * (t ^ 2) + 325017) * (t ^ 2) + -2449535) := by
  unfold Q21; ring

private lemma R21_upper_id (t : ℤ) :
    510614227431 * t ^ 13 - R21 t =
      t * (((((84516477361155 * (t ^ 2) + -4748664931035102) * (t ^ 2) +
        116426502704295630) * (t ^ 2) + -1232663508803909259) * (t ^ 2) +
        3852299111354453375) * (t ^ 2) + 6998115764183040000) := by
  unfold R21; ring

private lemma R21_lower_id (t : ℤ) :
    R21 t - 500000000000 * t ^ 13 =
      t * ((((((10614227431 * (t ^ 2) + -84516477361155) * (t ^ 2) +
        4748664931035102) * (t ^ 2) + -116426502704295630) * (t ^ 2) +
        1232663508803909259) * (t ^ 2) + -3852299111354453375) * (t ^ 2) +
        -6998115764183040000) := by
  unfold R21; ring

private lemma G8_21_horner (t : ℤ) :
    12 * Q21 t ^ 2 - 6 * Q21 t + 1 - 8 * R21 t =
      (((((((((((((78732 * t + -4084913819448) * t + -20207880) * t +
        676131818889240) * t + 1928505348) * t + -37989319448280816) * t +
        -85847137200) * t + 931412021634364554) * t + 1878742595268) * t +
        -9861308070431211702) * t + -19107372410280) * t +
        30818392890833676898) * t + 72002660594700) * t +
        55984926113479017210) * t + 1 := by
  unfold Q21 R21; ring

private lemma Q21_upper {t : ℤ} (ht : 51883781 ≤ t) : Q21 t < 81 * t ^ 7 := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (1 : ℤ) ≤ 10395 := by norm_num
  have h1 := horner_step (-325017) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 2449535 1 hU hu h1 (by norm_num) (by norm_num)
  have hpos : 0 < t * ((10395 * (t ^ 2) + -325017) * (t ^ 2) + 2449535) :=
    mul_pos (by omega) (by omega)
  have hid := Q21_upper_id t
  omega

private lemma Q21_lower {t : ℤ} (ht : 51883781 ≤ t) : 80 * t ^ 7 < Q21 t := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (1 : ℤ) ≤ 1 := le_rfl
  have h1 := horner_step (-10395) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 325017 3 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-2449535) 1 hU hu h2 (by norm_num) (by norm_num)
  have hpos : 0 < t * (((1 * (t ^ 2) + -10395) * (t ^ 2) + 325017) * (t ^ 2) + -2449535) :=
    mul_pos (by omega) (by omega)
  have hid := Q21_lower_id t
  omega

private lemma R21_upper {t : ℤ} (ht : 51883781 ≤ t) : R21 t < 510614227431 * t ^ 13 := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (4748664932 : ℤ) ≤ 84516477361155 := by norm_num
  have h1 := horner_step (-4748664931035102) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 116426502704295630 1232663508804 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-1232663508803909259) 0 hU hu h2 (by norm_num) (by norm_num)
  have h4 := horner_step 3852299111354453375 0 hU hu h3 (by norm_num) (by norm_num)
  have h5 := horner_step 6998115764183040000 1 hU hu h4 (by norm_num) (by norm_num)
  have hpos :
      0 < t * (((((84516477361155 * (t ^ 2) + -4748664931035102) * (t ^ 2) +
        116426502704295630) * (t ^ 2) + -1232663508803909259) * (t ^ 2) +
        3852299111354453375) * (t ^ 2) + 6998115764183040000) :=
    mul_pos (by omega) (by omega)
  have hid := R21_upper_id t
  omega

private lemma R21_lower {t : ℤ} (ht : 51883781 ≤ t) : 500000000000 * t ^ 13 < R21 t := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (84516478 : ℤ) ≤ 10614227431 := by norm_num
  have h1 := horner_step (-84516477361155) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 4748664931035102 116426502705 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-116426502704295630) 0 hU hu h2 (by norm_num) (by norm_num)
  have h4 := horner_step 1232663508803909259 3852306109471 hU hu h3 (by norm_num) (by norm_num)
  have h5 := horner_step (-3852299111354453375) 6998115764184 hU hu h4 (by norm_num) (by norm_num)
  have h6 := horner_step (-6998115764183040000) 1 hU hu h5 (by norm_num) (by norm_num)
  have hpos :
      0 < t * ((((((10614227431 * (t ^ 2) + -84516477361155) * (t ^ 2) +
        4748664931035102) * (t ^ 2) + -116426502704295630) * (t ^ 2) +
        1232663508803909259) * (t ^ 2) + -3852299111354453375) * (t ^ 2) +
        -6998115764183040000) :=
    mul_pos (by omega) (by omega)
  have hid := R21_lower_id t
  omega

private lemma G8_21_pos {t : ℤ} (ht : 51883781 ≤ t) :
    0 < 12 * Q21 t ^ 2 - 6 * Q21 t + 1 - 8 * R21 t := by
  have hT : (0 : ℤ) ≤ 51883781 := by norm_num
  have h0 : (78732 : ℤ) ≤ 78732 := le_rfl
  have h1 := horner_step (-4084913819448) 1 hT ht h0 (by norm_num) (by norm_num)
  have h2 := horner_step (-20207880) 0 hT ht h1 (by norm_num) (by norm_num)
  have h3 := horner_step 676131818889240 0 hT ht h2 (by norm_num) (by norm_num)
  have h4 := horner_step 1928505348 732200290 hT ht h3 (by norm_num) (by norm_num)
  have h5 := horner_step (-37989319448280816) 1655 hT ht h4 (by norm_num) (by norm_num)
  have h6 := horner_step (-85847137200) 0 hT ht h5 (by norm_num) (by norm_num)
  have h7 := horner_step 931412021634364554 0 hT ht h6 (by norm_num) (by norm_num)
  have h8 := horner_step 1878742595268 190065332179 hT ht h7 (by norm_num) (by norm_num)
  have h9 := horner_step (-9861308070431211702) 368273 hT ht h8 (by norm_num) (by norm_num)
  have h10 := horner_step (-19107372410280) 0 hT ht h9 (by norm_num) (by norm_num)
  have h11 := horner_step 30818392890833676898 0 hT ht h10 (by norm_num) (by norm_num)
  have h12 := horner_step 72002660594700 0 hT ht h11 (by norm_num) (by norm_num)
  have h13 := horner_step 55984926113479017210 0 hT ht h12 (by norm_num) (by norm_num)
  have h14 := horner_step 1 1 hT ht h13 (by norm_num) (by norm_num)
  rw [G8_21_horner t]
  omega

/-- Two-sided scaled cube sandwich for `k = 21` whenever `t ≥ 51883781`. -/
private lemma k21_runge_sandwich_eight {t : ℤ} (ht : 51883781 ≤ t) :
    (2 * Q21 t - 1) ^ 3 < 8 * (81 ^ 3 * P21 t) ∧ 8 * (81 ^ 3 * P21 t) < (2 * Q21 t) ^ 3 := by
  have hid : (2 * Q21 t) ^ 3 - 8 * (81 ^ 3 * P21 t) = 8 * R21 t := by
    have h := P21_runge_id t
    have h8 : (2 * Q21 t) ^ 3 = 8 * Q21 t ^ 3 := by ring
    linarith
  have hRpos : 0 < R21 t := lt_trans (mul_pos (by norm_num) (pow_pos (by omega) 13)) (R21_lower ht)
  refine ⟨?_, by omega⟩
  refine int_cube_lower_of_rem hid ?_
  have hG8 := G8_21_pos ht
  have heq : 3 * (2 * Q21 t) ^ 2 - 3 * (2 * Q21 t) + 1 - 8 * R21 t =
      12 * Q21 t ^ 2 - 6 * Q21 t + 1 - 8 * R21 t := by ring
  linarith

/-- Two-sided unscaled cube sandwich for `k = 21` whenever `t ≥ 51883781`. -/
private lemma k21_runge_sandwich_one {t : ℤ} (ht : 51883781 ≤ t) :
    (Q21 t - 1) ^ 3 < 81 ^ 3 * P21 t ∧ 81 ^ 3 * P21 t < Q21 t ^ 3 := by
  have hid := P21_runge_id t
  have hRpos : 0 < R21 t := lt_trans (mul_pos (by norm_num) (pow_pos (by omega) 13)) (R21_lower ht)
  refine ⟨?_, by omega⟩
  refine int_cube_lower_of_rem hid ?_
  have hG8 := G8_21_pos ht
  have hQ2 : 2 ≤ Q21 t := by
    have hlo := Q21_lower ht
    have ht7 : 1 ≤ t ^ 7 := one_le_pow₀ (by omega)
    omega
  have hdiff :
      8 * (3 * Q21 t ^ 2 - 3 * Q21 t + 1 - R21 t) -
        (12 * Q21 t ^ 2 - 6 * Q21 t + 1 - 8 * R21 t) =
      6 * Q21 t * (2 * Q21 t - 3) + 7 := by ring
  have hpos : 0 < 6 * Q21 t * (2 * Q21 t - 3) + 7 := by nlinarith
  linarith

private lemma k21_ratio_8_1_int_contradiction {tn tm : ℤ}
    (htn : 51883781 ≤ tn) (htm : tn < tm) (heq : 8 * P21 tn = P21 tm) : False := by
  have htm_ge : 51883781 ≤ tm := by omega
  obtain ⟨h8lo, h8hi⟩ := k21_runge_sandwich_eight htn
  obtain ⟨h1lo, h1hi⟩ := k21_runge_sandwich_one htm_ge
  have hscaled : (81 : ℤ) ^ 3 * P21 tm = 8 * ((81 : ℤ) ^ 3 * P21 tn) := by
    rw [← heq]; ring
  rw [hscaled] at h1lo h1hi
  have hQeq : 2 * Q21 tn = Q21 tm := int_cube_sandwich_unique h8lo h8hi h1lo h1hi
  have hReq : 8 * R21 tn = R21 tm := by
    have h1 := P21_runge_id tn
    have h2 := P21_runge_id tm
    have hcube : (2 * Q21 tn) ^ 3 = Q21 tm ^ 3 := congrArg (fun x => x ^ 3) hQeq
    have h8 : (2 * Q21 tn) ^ 3 = 8 * Q21 tn ^ 3 := by ring
    linarith
  have hlin : 8 * tm < 9 * tn := by
    rcases lt_or_ge (8 * tm) (9 * tn) with hlt | hge
    · exact hlt
    · exfalso
      have hpow : (9 * tn) ^ 7 ≤ (8 * tm) ^ 7 := int_pow_le_pow (by omega) hge 7
      have hQm_lo : 80 * tm ^ 7 < Q21 tm := Q21_lower htm_ge
      have hQn_hi : Q21 tn < 81 * tn ^ 7 := Q21_upper htn
      have hA : (8 * tm) ^ 7 = 2097152 * tm ^ 7 := by ring
      have hB : (9 * tn) ^ 7 = 4782969 * tn ^ 7 := by ring
      rw [hA, hB] at hpow
      have htn7 : 0 < tn ^ 7 := pow_pos (by omega) 7
      linarith
  have hRlt : R21 tm < 8 * R21 tn := by
    have hpow : (8 * tm) ^ 13 < (9 * tn) ^ 13 := int_pow_lt_pow (by omega) hlin (by omega)
    have hRm_hi : R21 tm < 510614227431 * tm ^ 13 := R21_upper htm_ge
    have hRn_lo : 500000000000 * tn ^ 13 < R21 tn := R21_lower htn
    have hA : (8 * tm) ^ 13 = 549755813888 * tm ^ 13 := by ring
    have hB : (9 * tn) ^ 13 = 2541865828329 * tn ^ 13 := by ring
    rw [hA, hB] at hpow
    have htn13 : 0 < tn ^ 13 := pow_pos (by omega) 13
    linarith
  omega

/-- Theorem (Part 1): Unconditional cube Runge bound for `k = 21, R = 8/1 = 2^3`.
For all `n < m`, if `8 * ∏ i ∈ Finset.Ioc n (n + 21), i = ∏ i ∈ Finset.Ioc m (m + 21), i`,
then `n < 51883770` (equivalently `n + 11 < 51883781`). -/
private theorem k21_ratio_8_1_runge_bound {n m : ℕ} (hnm : n < m)
    (heq : 8 * ∏ i ∈ Finset.Ioc n (n + 21), i = ∏ i ∈ Finset.Ioc m (m + 21), i) :
    n < 51883770 := by
  rcases lt_or_ge n 51883770 with hlt | hge
  · exact hlt
  · exfalso
    change 8 * B 21 n = B 21 m at heq
    have heqZ : (8 : ℤ) * ((B 21 n : ℕ) : ℤ) = ((B 21 m : ℕ) : ℤ) := by exact_mod_cast heq
    rw [B_21_cast, B_21_cast] at heqZ
    exact k21_ratio_8_1_int_contradiction (by omega) (by omega) heqZ

/-- Corollary (Part 1): Zero `k = 21, R = 8/1` collisions for all `n ≥ 51883770`. -/
private theorem k21_ratio_8_1_no_collision_ge {n m : ℕ} (hn : 51883770 ≤ n) (hnm : n < m) :
    8 * ∏ i ∈ Finset.Ioc n (n + 21), i ≠ ∏ i ∈ Finset.Ioc m (m + 21), i :=
  fun heq => absurd (k21_ratio_8_1_runge_bound hnm heq) (by omega)

-- =============================================================================
-- SECTION 3: PART 2 -- k = 27, R = 8/1 = 2^3 UNCONDITIONAL CUBE RUNGE BOUND
-- =============================================================================

/-- Centered 27-term product `P27 t = t * ∏_{j=1}^{13} (t^2 - j^2)`. -/
private def P27 (t : ℤ) : ℤ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9) * (t ^ 2 - 16) * (t ^ 2 - 25) *
  (t ^ 2 - 36) * (t ^ 2 - 49) * (t ^ 2 - 64) * (t ^ 2 - 81) * (t ^ 2 - 100) *
  (t ^ 2 - 121) * (t ^ 2 - 144) * (t ^ 2 - 169)

/-- Monic centered degree-9 cube Runge trapping polynomial `Q27 t` (`M27 = 1`). -/
private def Q27 (t : ℤ) : ℤ :=
  t ^ 9 - 273 * t ^ 7 + 22386 * t ^ 5 - 613990 * t ^ 3 + 2772315 * t

/-- Centered cube Runge remainder `R27 t = Q27 t ^ 3 - P27 t`. -/
private def R27 (t : ℤ) : ℤ :=
  508090401 * t ^ 17 - 197742114594 * t ^ 15 + 29531771414145 * t ^ 13 -
  2178627935141385 * t ^ 11 + 83687022822403845 * t ^ 9 -
  1590869006754419574 * t ^ 7 + 12705414524358907806 * t ^ 5 -
  39605379119381836125 * t ^ 3 + 38775788043632640000 * t

private def p27_chunk1 (u : ℤ) : ℤ :=
  (u - 1) * (u - 4) * (u - 9) * (u - 16)

private def p27_chunk2 (u : ℤ) : ℤ :=
  (u - 25) * (u - 36) * (u - 49) * (u - 64)

private def p27_chunk3 (u : ℤ) : ℤ :=
  (u - 81) * (u - 100) * (u - 121) * (u - 144) * (u - 169)

private lemma p27_chunk1_eq (u : ℤ) :
    p27_chunk1 u = u ^ 4 - 30 * u ^ 3 + 273 * u ^ 2 - 820 * u + 576 := by
  unfold p27_chunk1; ring

private lemma p27_chunk2_eq (u : ℤ) :
    p27_chunk2 u = u ^ 4 - 174 * u ^ 3 + 10929 * u ^ 2 - 292996 * u + 2822400 := by
  unfold p27_chunk2; ring

private lemma p27_chunk3_eq (u : ℤ) :
    p27_chunk3 u =
      u ^ 5 - 615 * u ^ 4 + 148863 * u ^ 3 - 17719885 * u ^ 2 +
        1036875636 * u - 23851713600 := by
  unfold p27_chunk3; ring

private lemma r27_u_id (u : ℤ) :
    u * (u ^ 4 - 273 * u ^ 3 + 22386 * u ^ 2 - 613990 * u + 2772315) ^ 3 -
      p27_chunk1 u * p27_chunk2 u * p27_chunk3 u =
      508090401 * u ^ 8 - 197742114594 * u ^ 7 + 29531771414145 * u ^ 6 -
        2178627935141385 * u ^ 5 + 83687022822403845 * u ^ 4 -
        1590869006754419574 * u ^ 3 + 12705414524358907806 * u ^ 2 -
        39605379119381836125 * u + 38775788043632640000 := by
  rw [p27_chunk1_eq, p27_chunk2_eq, p27_chunk3_eq]
  ring

private lemma cube_factor_id_1 (a b c : ℤ) :
    (a * b) ^ 3 - a * c = a * (a ^ 2 * b ^ 3 - c) := by
  ring

/-- Exact cube Runge identity for `k = 27`: `Q27 t ^ 3 - P27 t = R27 t`. -/
private lemma P27_runge_id (t : ℤ) : Q27 t ^ 3 - P27 t = R27 t := by
  have hu := r27_u_id (t ^ 2)
  have hQ : Q27 t =
      t * ((t ^ 2) ^ 4 - 273 * (t ^ 2) ^ 3 + 22386 * (t ^ 2) ^ 2 -
        613990 * (t ^ 2) + 2772315) := by
    unfold Q27; ring
  have hP : P27 t = t * (p27_chunk1 (t ^ 2) * p27_chunk2 (t ^ 2) * p27_chunk3 (t ^ 2)) := by
    unfold P27 p27_chunk1 p27_chunk2 p27_chunk3; ac_rfl
  have hR : R27 t =
      t * (508090401 * (t ^ 2) ^ 8 - 197742114594 * (t ^ 2) ^ 7 +
        29531771414145 * (t ^ 2) ^ 6 - 2178627935141385 * (t ^ 2) ^ 5 +
        83687022822403845 * (t ^ 2) ^ 4 - 1590869006754419574 * (t ^ 2) ^ 3 +
        12705414524358907806 * (t ^ 2) ^ 2 - 39605379119381836125 * (t ^ 2) +
        38775788043632640000) := by
    unfold R27; ring
  rw [hQ, hP, hR, cube_factor_id_1, hu]

private lemma B_27_eq (n : ℕ) :
    B 27 n =
      (n + 27) * ((n + 26) * ((n + 25) * ((n + 24) * ((n + 23) * ((n + 22) *
      ((n + 21) * ((n + 20) * ((n + 19) * ((n + 18) * ((n + 17) * ((n + 16) *
      ((n + 15) * ((n + 14) * ((n + 13) * ((n + 12) * ((n + 11) * ((n + 10) *
      ((n + 9) * ((n + 8) * ((n + 7) * ((n + 6) * ((n + 5) * ((n + 4) *
      ((n + 3) * ((n + 2) * (n + 1)))))))))))))))))))))))))) := by
  simp only [B_succ, B_zero, mul_one]

private lemma pair_prod_27 (t : ℤ) :
    (t + 13) * ((t + 12) * ((t + 11) * ((t + 10) * ((t + 9) * ((t + 8) * ((t + 7) *
    ((t + 6) * ((t + 5) * ((t + 4) * ((t + 3) * ((t + 2) * ((t + 1) * (t * ((t - 1) *
    ((t - 2) * ((t - 3) * ((t - 4) * ((t - 5) * ((t - 6) * ((t - 7) * ((t - 8) *
    ((t - 9) * ((t - 10) * ((t - 11) * ((t - 12) * (t - 13)))))))))))))))))))))))))) =
      P27 t := by
  unfold P27
  have h1 : (t + 1) * (t - 1) = t ^ 2 - 1 := by ring
  have h2 : (t + 2) * (t - 2) = t ^ 2 - 4 := by ring
  have h3 : (t + 3) * (t - 3) = t ^ 2 - 9 := by ring
  have h4 : (t + 4) * (t - 4) = t ^ 2 - 16 := by ring
  have h5 : (t + 5) * (t - 5) = t ^ 2 - 25 := by ring
  have h6 : (t + 6) * (t - 6) = t ^ 2 - 36 := by ring
  have h7 : (t + 7) * (t - 7) = t ^ 2 - 49 := by ring
  have h8 : (t + 8) * (t - 8) = t ^ 2 - 64 := by ring
  have h9 : (t + 9) * (t - 9) = t ^ 2 - 81 := by ring
  have h10 : (t + 10) * (t - 10) = t ^ 2 - 100 := by ring
  have h11 : (t + 11) * (t - 11) = t ^ 2 - 121 := by ring
  have h12 : (t + 12) * (t - 12) = t ^ 2 - 144 := by ring
  have h13 : (t + 13) * (t - 13) = t ^ 2 - 169 := by ring
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12, ← h13]
  ac_rfl

private lemma B_27_cast (n : ℕ) : ((B 27 n : ℕ) : ℤ) = P27 ((n : ℤ) + 14) := by
  rw [B_27_eq]
  push_cast
  have h27 : (n : ℤ) + 27 = ((n : ℤ) + 14) + 13 := by omega
  have h26 : (n : ℤ) + 26 = ((n : ℤ) + 14) + 12 := by omega
  have h25 : (n : ℤ) + 25 = ((n : ℤ) + 14) + 11 := by omega
  have h24 : (n : ℤ) + 24 = ((n : ℤ) + 14) + 10 := by omega
  have h23 : (n : ℤ) + 23 = ((n : ℤ) + 14) + 9 := by omega
  have h22 : (n : ℤ) + 22 = ((n : ℤ) + 14) + 8 := by omega
  have h21 : (n : ℤ) + 21 = ((n : ℤ) + 14) + 7 := by omega
  have h20 : (n : ℤ) + 20 = ((n : ℤ) + 14) + 6 := by omega
  have h19 : (n : ℤ) + 19 = ((n : ℤ) + 14) + 5 := by omega
  have h18 : (n : ℤ) + 18 = ((n : ℤ) + 14) + 4 := by omega
  have h17 : (n : ℤ) + 17 = ((n : ℤ) + 14) + 3 := by omega
  have h16 : (n : ℤ) + 16 = ((n : ℤ) + 14) + 2 := by omega
  have h15 : (n : ℤ) + 15 = ((n : ℤ) + 14) + 1 := by omega
  have h13 : (n : ℤ) + 13 = ((n : ℤ) + 14) - 1 := by omega
  have h12 : (n : ℤ) + 12 = ((n : ℤ) + 14) - 2 := by omega
  have h11 : (n : ℤ) + 11 = ((n : ℤ) + 14) - 3 := by omega
  have h10 : (n : ℤ) + 10 = ((n : ℤ) + 14) - 4 := by omega
  have h9 : (n : ℤ) + 9 = ((n : ℤ) + 14) - 5 := by omega
  have h8 : (n : ℤ) + 8 = ((n : ℤ) + 14) - 6 := by omega
  have h7 : (n : ℤ) + 7 = ((n : ℤ) + 14) - 7 := by omega
  have h6 : (n : ℤ) + 6 = ((n : ℤ) + 14) - 8 := by omega
  have h5 : (n : ℤ) + 5 = ((n : ℤ) + 14) - 9 := by omega
  have h4 : (n : ℤ) + 4 = ((n : ℤ) + 14) - 10 := by omega
  have h3 : (n : ℤ) + 3 = ((n : ℤ) + 14) - 11 := by omega
  have h2 : (n : ℤ) + 2 = ((n : ℤ) + 14) - 12 := by omega
  have h1 : (n : ℤ) + 1 = ((n : ℤ) + 14) - 13 := by omega
  rw [h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15,
      h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  exact pair_prod_27 ((n : ℤ) + 14)

private lemma Q27_upper_id (t : ℤ) :
    t ^ 9 - Q27 t =
      t * (((273 * (t ^ 2) + -22386) * (t ^ 2) + 613990) * (t ^ 2) + -2772315) := by
  unfold Q27; ring

private lemma Q27_lower_id (t : ℤ) :
    10 * Q27 t - 9 * t ^ 9 =
      t * ((((1 * (t ^ 2) + -2730) * (t ^ 2) + 223860) * (t ^ 2) + -6139900) * (t ^ 2) +
        27723150) := by
  unfold Q27; ring

private lemma R27_upper_id (t : ℤ) :
    508090401 * t ^ 17 - R27 t =
      t * (((((((197742114594 * (t ^ 2) + -29531771414145) * (t ^ 2) +
        2178627935141385) * (t ^ 2) + -83687022822403845) * (t ^ 2) +
        1590869006754419574) * (t ^ 2) + -12705414524358907806) * (t ^ 2) +
        39605379119381836125) * (t ^ 2) + -38775788043632640000) := by
  unfold R27; ring

private lemma R27_lower_id (t : ℤ) :
    R27 t - 500000000 * t ^ 17 =
      t * ((((((((8090401 * (t ^ 2) + -197742114594) * (t ^ 2) +
        29531771414145) * (t ^ 2) + -2178627935141385) * (t ^ 2) +
        83687022822403845) * (t ^ 2) + -1590869006754419574) * (t ^ 2) +
        12705414524358907806) * (t ^ 2) + -39605379119381836125) * (t ^ 2) +
        38775788043632640000) := by
  unfold R27; ring

private lemma G8_27_horner (t : ℤ) :
    12 * Q27 t ^ 2 - 6 * Q27 t + 1 - 8 * R27 t =
      (((((((((((((((((12 * t + -4064723208) * t + -6552) * t +
        1581936916752) * t + 1431612) * t + -236254171313160) * t +
        -161408832) * t + 17429023481131080) * t + 10102993992) * t +
        -669496182579230766) * t + -348038931240) * t +
        12726952054035358230) * t + 6013269687360) * t +
        -101643316194871396764) * t + -40852168484400) * t +
        316843032955058372940) * t + 92228765510700) * t +
        -310206304349077753890) * t + 1 := by
  unfold Q27 R27; ring

private lemma Q27_upper {t : ℤ} (ht : 338726935 ≤ t) : Q27 t < t ^ 9 := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (1 : ℤ) ≤ 273 := by norm_num
  have h1 := horner_step (-22386) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 613990 3 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-2772315) 1 hU hu h2 (by norm_num) (by norm_num)
  have hpos :
      0 < t * (((273 * (t ^ 2) + -22386) * (t ^ 2) + 613990) * (t ^ 2) + -2772315) :=
    mul_pos (by omega) (by omega)
  have hid := Q27_upper_id t
  omega

private lemma Q27_lower {t : ℤ} (ht : 338726935 ≤ t) : 9 * t ^ 9 < 10 * Q27 t := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (1 : ℤ) ≤ 1 := le_rfl
  have h1 := horner_step (-2730) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 223860 7 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-6139900) 0 hU hu h2 (by norm_num) (by norm_num)
  have h4 := horner_step 27723150 1 hU hu h3 (by norm_num) (by norm_num)
  have hpos :
      0 < t * ((((1 * (t ^ 2) + -2730) * (t ^ 2) + 223860) * (t ^ 2) + -6139900) * (t ^ 2) +
        27723150) :=
    mul_pos (by omega) (by omega)
  have hid := Q27_lower_id t
  omega

private lemma R27_upper {t : ℤ} (ht : 338726935 ≤ t) : R27 t < 508090401 * t ^ 17 := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (29531772 : ℤ) ≤ 197742114594 := by norm_num
  have h1 := horner_step (-29531771414145) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 2178627935141385 83687022823 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-83687022822403845) 0 hU hu h2 (by norm_num) (by norm_num)
  have h4 := horner_step 1590869006754419574 12705414524359 hU hu h3 (by norm_num) (by norm_num)
  have h5 := horner_step (-12705414524358907806) 0 hU hu h4 (by norm_num) (by norm_num)
  have h6 := horner_step 39605379119381836125 38775788043633 hU hu h5 (by norm_num) (by norm_num)
  have h7 := horner_step (-38775788043632640000) 1 hU hu h6 (by norm_num) (by norm_num)
  have hpos :
      0 < t * (((((((197742114594 * (t ^ 2) + -29531771414145) * (t ^ 2) +
        2178627935141385) * (t ^ 2) + -83687022822403845) * (t ^ 2) +
        1590869006754419574) * (t ^ 2) + -12705414524358907806) * (t ^ 2) +
        39605379119381836125) * (t ^ 2) + -38775788043632640000) :=
    mul_pos (by omega) (by omega)
  have hid := R27_upper_id t
  omega

private lemma R27_lower {t : ℤ} (ht : 338726935 ≤ t) : 500000000 * t ^ 17 < R27 t := by
  have hu : (1000000 : ℤ) ≤ t ^ 2 := by nlinarith
  have hU : (0 : ℤ) ≤ 1000000 := by norm_num
  have h0 : (197743 : ℤ) ≤ 8090401 := by norm_num
  have h1 := horner_step (-197742114594) 0 hU hu h0 (by norm_num) (by norm_num)
  have h2 := horner_step 29531771414145 2178627936 hU hu h1 (by norm_num) (by norm_num)
  have h3 := horner_step (-2178627935141385) 0 hU hu h2 (by norm_num) (by norm_num)
  have h4 := horner_step 83687022822403845 1590869006755 hU hu h3 (by norm_num) (by norm_num)
  have h5 := horner_step (-1590869006754419574) 0 hU hu h4 (by norm_num) (by norm_num)
  have h6 := horner_step 12705414524358907806 39605379119382 hU hu h5 (by norm_num) (by norm_num)
  have h7 := horner_step (-39605379119381836125) 0 hU hu h6 (by norm_num) (by norm_num)
  have h8 := horner_step 38775788043632640000 1 hU hu h7 (by norm_num) (by norm_num)
  have hpos :
      0 < t * ((((((((8090401 * (t ^ 2) + -197742114594) * (t ^ 2) +
        29531771414145) * (t ^ 2) + -2178627935141385) * (t ^ 2) +
        83687022822403845) * (t ^ 2) + -1590869006754419574) * (t ^ 2) +
        12705414524358907806) * (t ^ 2) + -39605379119381836125) * (t ^ 2) +
        38775788043632640000) :=
    mul_pos (by omega) (by omega)
  have hid := R27_lower_id t
  omega

private lemma G8_27_pos {t : ℤ} (ht : 338726935 ≤ t) :
    0 < 12 * Q27 t ^ 2 - 6 * Q27 t + 1 - 8 * R27 t := by
  have hT : (0 : ℤ) ≤ 338726935 := by norm_num
  have h0 : (12 : ℤ) ≤ 12 := le_rfl
  have h1 := horner_step (-4064723208) 1 hT ht h0 (by norm_num) (by norm_num)
  have h2 := horner_step (-6552) 0 hT ht h1 (by norm_num) (by norm_num)
  have h3 := horner_step 1581936916752 0 hT ht h2 (by norm_num) (by norm_num)
  have h4 := horner_step 1431612 697477 hT ht h3 (by norm_num) (by norm_num)
  have h5 := horner_step (-236254171313160) 1 hT ht h4 (by norm_num) (by norm_num)
  have h6 := horner_step (-161408832) 0 hT ht h5 (by norm_num) (by norm_num)
  have h7 := horner_step 17429023481131080 0 hT ht h6 (by norm_num) (by norm_num)
  have h8 := horner_step 10102993992 1976507073 hT ht h7 (by norm_num) (by norm_num)
  have h9 := horner_step (-669496182579230766) 1028 hT ht h8 (by norm_num) (by norm_num)
  have h10 := horner_step (-348038931240) 0 hT ht h9 (by norm_num) (by norm_num)
  have h11 := horner_step 12726952054035358230 0 hT ht h10 (by norm_num) (by norm_num)
  have h12 := horner_step 6013269687360 300074501589 hT ht h11 (by norm_num) (by norm_num)
  have h13 := horner_step (-101643316194871396764) 120606 hT ht h12 (by norm_num) (by norm_num)
  have h14 := horner_step (-40852168484400) 0 hT ht h13 (by norm_num) (by norm_num)
  have h15 := horner_step 316843032955058372940 0 hT ht h14 (by norm_num) (by norm_num)
  have h16 := horner_step 92228765510700 915800523360 hT ht h15 (by norm_num) (by norm_num)
  have h17 := horner_step (-310206304349077753890) 0 hT ht h16 (by norm_num) (by norm_num)
  have h18 := horner_step 1 1 hT ht h17 (by norm_num) (by norm_num)
  rw [G8_27_horner t]
  omega

/-- Two-sided scaled cube sandwich for `k = 27` whenever `t ≥ 338726935`. -/
private lemma k27_runge_sandwich_eight {t : ℤ} (ht : 338726935 ≤ t) :
    (2 * Q27 t - 1) ^ 3 < 8 * P27 t ∧ 8 * P27 t < (2 * Q27 t) ^ 3 := by
  have hid : (2 * Q27 t) ^ 3 - 8 * P27 t = 8 * R27 t := by
    have h := P27_runge_id t
    have h8 : (2 * Q27 t) ^ 3 = 8 * Q27 t ^ 3 := by ring
    linarith
  have hRpos : 0 < R27 t := lt_trans (mul_pos (by norm_num) (pow_pos (by omega) 17)) (R27_lower ht)
  refine ⟨?_, by omega⟩
  refine int_cube_lower_of_rem hid ?_
  have hG8 := G8_27_pos ht
  have heq : 3 * (2 * Q27 t) ^ 2 - 3 * (2 * Q27 t) + 1 - 8 * R27 t =
      12 * Q27 t ^ 2 - 6 * Q27 t + 1 - 8 * R27 t := by ring
  linarith

/-- Two-sided unscaled cube sandwich for `k = 27` whenever `t ≥ 338726935`. -/
private lemma k27_runge_sandwich_one {t : ℤ} (ht : 338726935 ≤ t) :
    (Q27 t - 1) ^ 3 < P27 t ∧ P27 t < Q27 t ^ 3 := by
  have hid := P27_runge_id t
  have hRpos : 0 < R27 t := lt_trans (mul_pos (by norm_num) (pow_pos (by omega) 17)) (R27_lower ht)
  refine ⟨?_, by omega⟩
  refine int_cube_lower_of_rem hid ?_
  have hG8 := G8_27_pos ht
  have hQ2 : 2 ≤ Q27 t := by
    have hlo := Q27_lower ht
    have ht9 : 100 ≤ t ^ 9 := by
      have h1 : 100 ≤ t ^ 2 := by nlinarith
      have h2 : 1 ≤ t ^ 7 := one_le_pow₀ (by omega)
      have h3 : t ^ 9 = t ^ 2 * t ^ 7 := by ring
      nlinarith
    omega
  have hdiff :
      8 * (3 * Q27 t ^ 2 - 3 * Q27 t + 1 - R27 t) -
        (12 * Q27 t ^ 2 - 6 * Q27 t + 1 - 8 * R27 t) =
      6 * Q27 t * (2 * Q27 t - 3) + 7 := by ring
  have hpos : 0 < 6 * Q27 t * (2 * Q27 t - 3) + 7 := by nlinarith
  linarith

private lemma k27_ratio_8_1_int_contradiction {tn tm : ℤ}
    (htn : 338726935 ≤ tn) (htm : tn < tm) (heq : 8 * P27 tn = P27 tm) : False := by
  have htm_ge : 338726935 ≤ tm := by omega
  obtain ⟨h8lo, h8hi⟩ := k27_runge_sandwich_eight htn
  obtain ⟨h1lo, h1hi⟩ := k27_runge_sandwich_one htm_ge
  rw [← heq] at h1lo h1hi
  have hQeq : 2 * Q27 tn = Q27 tm := int_cube_sandwich_unique h8lo h8hi h1lo h1hi
  have hReq : 8 * R27 tn = R27 tm := by
    have h1 := P27_runge_id tn
    have h2 := P27_runge_id tm
    have hcube : (2 * Q27 tn) ^ 3 = Q27 tm ^ 3 := congrArg (fun x => x ^ 3) hQeq
    have h8 : (2 * Q27 tn) ^ 3 = 8 * Q27 tn ^ 3 := by ring
    linarith
  have hlin : 10 * tm < 11 * tn := by
    rcases lt_or_ge (10 * tm) (11 * tn) with hlt | hge
    · exact hlt
    · exfalso
      have hpow : (11 * tn) ^ 9 ≤ (10 * tm) ^ 9 := int_pow_le_pow (by omega) hge 9
      have hQm_lo : 9 * tm ^ 9 < 10 * Q27 tm := Q27_lower htm_ge
      have hQn_hi : Q27 tn < tn ^ 9 := Q27_upper htn
      have hA : (10 * tm) ^ 9 = 1000000000 * tm ^ 9 := by ring
      have hB : (11 * tn) ^ 9 = 2357947691 * tn ^ 9 := by ring
      rw [hA, hB] at hpow
      have htn9 : 0 < tn ^ 9 := pow_pos (by omega) 9
      linarith
  have hRlt : R27 tm < 8 * R27 tn := by
    have hpow : (10 * tm) ^ 17 < (11 * tn) ^ 17 := int_pow_lt_pow (by omega) hlin (by omega)
    have hRm_hi : R27 tm < 508090401 * tm ^ 17 := R27_upper htm_ge
    have hRn_lo : 500000000 * tn ^ 17 < R27 tn := R27_lower htn
    have hA : (10 * tm) ^ 17 = 100000000000000000 * tm ^ 17 := by ring
    have hB : (11 * tn) ^ 17 = 505447028499293771 * tn ^ 17 := by ring
    rw [hA, hB] at hpow
    have htn17 : 0 < tn ^ 17 := pow_pos (by omega) 17
    linarith
  omega

/-- Theorem (Part 2): Unconditional cube Runge bound for `k = 27, R = 8/1 = 2^3`.
For all `n < m`, if `8 * ∏ i ∈ Finset.Ioc n (n + 27), i = ∏ i ∈ Finset.Ioc m (m + 27), i`,
then `n < 338726921` (equivalently `n + 14 < 338726935`). -/
private theorem k27_ratio_8_1_runge_bound {n m : ℕ} (hnm : n < m)
    (heq : 8 * ∏ i ∈ Finset.Ioc n (n + 27), i = ∏ i ∈ Finset.Ioc m (m + 27), i) :
    n < 338726921 := by
  rcases lt_or_ge n 338726921 with hlt | hge
  · exact hlt
  · exfalso
    change 8 * B 27 n = B 27 m at heq
    have heqZ : (8 : ℤ) * ((B 27 n : ℕ) : ℤ) = ((B 27 m : ℕ) : ℤ) := by exact_mod_cast heq
    rw [B_27_cast, B_27_cast] at heqZ
    exact k27_ratio_8_1_int_contradiction (by omega) (by omega) heqZ

/-- Corollary (Part 2): Zero `k = 27, R = 8/1` collisions for all `n ≥ 338726921`. -/
private theorem k27_ratio_8_1_no_collision_ge {n m : ℕ} (hn : 338726921 ≤ n) (hnm : n < m) :
    8 * ∏ i ∈ Finset.Ioc n (n + 27), i ≠ ∏ i ∈ Finset.Ioc m (m + 27), i :=
  fun heq => absurd (k27_ratio_8_1_runge_bound hnm heq) (by omega)

end Erdos677RungeK21K27Unconditional


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Unconditional Square-Ratio Runge Height Bounds for k in {22, 24, 26, 28}

Compact, self-contained pure-`ℤ`/`ℕ` formalization in Lean 4.33.1 covering all 30 surviving
coprime square ratios `(a, b) = (A^2, B^2)` with `A > B ≥ 1` and `k * a * b ∣ L(k)` across
`k ∈ {22, 24, 26, 28}` (zero `Real`/`log`/`ℚ` casts; all polynomial identities use
universally-quantified free-variable ring lemmas):

1. General pure-`ℤ` Runge squeeze and centered-product infrastructure:
   - `runge_square_squeeze_eq`
   - `prod_Ioc_even_centered`
2. Exact square-ratio census obstruction for `k = 24`:
   - `k24_no_square_ratios`: `L(24) / 24 = 223092870 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23`
     is squarefree, so `k = 24` has 0 surviving square ratios.
3. Three unconditional square-ratio Runge height bound theorems (30 surviving families total):
   - `k22_square_ratio_runge_bound`: `2 * n + 23 < 904840970694263 * A` for all `1 ≤ B < A`
     (4 surviving ratios `{4/1, 9/1, 9/4, 36/1}`, uniform bound `2 * n + 23 < 5429045824165578`).
   - `k26_square_ratio_runge_bound`: `2 * n + 27 < 7795401885802394663 * A` for all `1 ≤ B < A`
     (13 surviving ratios with `A ≤ 30`, uniform bound `2 * n + 27 < 233862056574071839890`).
   - `k28_square_ratio_runge_bound_sq` / `k28_square_ratio_runge_bound`:
     `(2 * n + 29) ^ 2 < 10549379989670314276 * A` for all `1 ≤ B < A`, and
     `2 * n + 29 < 17789924106` for all `1 ≤ B < A ≤ 30` (13 surviving ratios).
-/

namespace Erdos677RungeK22K24K26K28Squares

open Finset

-- =============================================================================
-- SECTION 1: GENERAL PURE-ℤ RUNGE SQUEEZE AND CENTERED-PRODUCT LEMMAS
-- =============================================================================

private lemma horner_pos {a s b : ℤ} (ha : 0 < a) (hs : 0 ≤ s) (hb : 0 < b) :
    0 < a * s + b := by
  have : 0 ≤ a * s := mul_nonneg (le_of_lt ha) hs
  omega

private lemma int_pow_pos {a : ℤ} (ha : 0 < a) : ∀ d : ℕ, 0 < a ^ d
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ]
      exact mul_pos (int_pow_pos ha d) ha

private lemma int_pow_nonneg {a : ℤ} (ha : 0 ≤ a) : ∀ d : ℕ, 0 ≤ a ^ d
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ]
      exact mul_nonneg (int_pow_nonneg ha d) ha

private lemma int_pow_le_pow_left {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ d : ℕ, a ^ d ≤ b ^ d :=
  fun d => pow_le_pow_left₀ ha hab d

private lemma int_pow_lt_pow_left {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ {d : ℕ}, 1 ≤ d → a ^ d < b ^ d :=
  fun hd => pow_lt_pow_left₀ hab ha (by omega)

/-- Pure-`ℤ` Runge square squeeze uniqueness:
if `(a - 1) ^ 2 < x < a ^ 2` and `(b - 1) ^ 2 < x < b ^ 2` with `1 ≤ a, b`, then `a = b`. -/
private theorem runge_square_squeeze_eq {x a b : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha1 : (a - 1) ^ 2 < x) (ha2 : x < a ^ 2)
    (hb1 : (b - 1) ^ 2 < x) (hb2 : x < b ^ 2) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hle : a ^ 2 ≤ (b - 1) ^ 2 := int_pow_le_pow_left (by omega) (by omega) 2
    omega
  · have hle : b ^ 2 ≤ (a - 1) ^ 2 := int_pow_le_pow_left (by omega) (by omega) 2
    omega

private lemma sq_sub_one_id (a : ℤ) : (a - 1) ^ 2 = a ^ 2 - (2 * a - 1) := by ring

private lemma ratio_g1 (A : ℤ) :
    (10 * A - 1) ^ 2 * A - (10 * A) ^ 2 * (A - 1) = 80 * A ^ 2 + A := by ring

private lemma ratio_g2 (A : ℤ) :
    (10 * A - 1) * A - (10 * A) * (A - 1) = 9 * A := by ring

private lemma nat_cast_prod_Ioc (n : ℕ) : ∀ k : ℕ,
    ((∏ i ∈ Ioc n (n + k), i : ℕ) : ℤ) = ∏ i ∈ Ioc n (n + k), (i : ℤ)
  | 0 => by
      have h : Ioc n (n + 0) = ∅ := by
        ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [h, prod_empty, prod_empty]; rfl
  | k + 1 => by
      have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot : n + k + 1 ∉ Ioc n (n + k) := by simp only [mem_Ioc]; omega
      rw [h, prod_insert hnot, prod_insert hnot, Nat.cast_mul, nat_cast_prod_Ioc n k]

private lemma even_pair_id (n r : ℤ) :
    4 * (n + 1) * (n + 2 * r + 2) =
      (2 * n + 2 * r + 3) ^ 2 - (2 * r + 1) ^ 2 := by ring

/-- General pure-`ℤ` centered product identity for any even block length `k = 2 * r`:
`2 ^ (2 * r) * ∏ i ∈ Ioc n (n + 2 * r), (i : ℤ) = ∏ j ∈ range r, ((2 * n + 2 * r + 1) ^ 2 - (2 * j + 1) ^ 2)`. -/
private theorem prod_Ioc_even_centered (r : ℕ) : ∀ n : ℕ,
    (2 : ℤ) ^ (2 * r) * ∏ i ∈ Ioc n (n + 2 * r), (i : ℤ) =
      ∏ j ∈ range r, ((2 * (n : ℤ) + 2 * (r : ℤ) + 1) ^ 2 - (2 * (j : ℤ) + 1) ^ 2) := by
  induction r with
  | zero =>
      intro n
      have h : Ioc n (n + 2 * 0) = ∅ := by
        ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [h, prod_empty, prod_range_zero]; norm_num
  | succ r ih =>
      intro n
      have hset : Ioc n (n + 2 * (r + 1)) =
          insert (n + 1) (insert (n + 2 * r + 2) (Ioc (n + 1) ((n + 1) + 2 * r))) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot1 : n + 1 ∉ insert (n + 2 * r + 2) (Ioc (n + 1) ((n + 1) + 2 * r)) := by
        simp only [mem_insert, mem_Ioc]; omega
      have hnot2 : n + 2 * r + 2 ∉ Ioc (n + 1) ((n + 1) + 2 * r) := by
        simp only [mem_Ioc]; omega
      rw [hset, prod_insert hnot1, prod_insert hnot2]
      have hpow : (2 : ℤ) ^ (2 * (r + 1)) = 4 * (2 : ℤ) ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
      have hih := ih (n + 1)
      have hcast_t : 2 * ((n + 1 : ℕ) : ℤ) + 2 * (r : ℤ) + 1 =
          2 * (n : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast_t] at hih
      have hpair : 4 * ((n + 1 : ℕ) : ℤ) * ((n + 2 * r + 2 : ℕ) : ℤ) =
          (2 * (n : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - (2 * (r : ℤ) + 1) ^ 2 := by
        push_cast
        have := even_pair_id (n : ℤ) (r : ℤ)
        linarith
      rw [prod_range_succ]
      calc
        (2 : ℤ) ^ (2 * (r + 1)) * (((n + 1 : ℕ) : ℤ) * (((n + 2 * r + 2 : ℕ) : ℤ) *
            ∏ i ∈ Ioc (n + 1) ((n + 1) + 2 * r), (i : ℤ)))
            = ((2 : ℤ) ^ (2 * r) * ∏ i ∈ Ioc (n + 1) ((n + 1) + 2 * r), (i : ℤ)) *
                (4 * ((n + 1 : ℕ) : ℤ) * ((n + 2 * r + 2 : ℕ) : ℤ)) := by
              rw [hpow]; ring
        _ = (∏ j ∈ range r, ((2 * (n : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - (2 * (j : ℤ) + 1) ^ 2)) *
              ((2 * (n : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - (2 * (r : ℤ) + 1) ^ 2) := by
              rw [hih, hpair]

/-- The 4 surviving coprime square ratios for `k = 22` (`{4/1, 9/1, 9/4, 36/1}`). -/
private def isFourSquareRatio (a b : ℕ) : Prop :=
  (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨ (a = 9 ∧ b = 4) ∨ (a = 36 ∧ b = 1)

/-- The 13 surviving coprime square ratios for `k = 26` and `k = 28` (`A ≤ 30`). -/
private def isThirteenSquareRatio (a b : ℕ) : Prop :=
  (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨ (a = 9 ∧ b = 4) ∨
  (a = 25 ∧ b = 1) ∨ (a = 25 ∧ b = 4) ∨ (a = 25 ∧ b = 9) ∨
  (a = 36 ∧ b = 1) ∨ (a = 36 ∧ b = 25) ∨ (a = 100 ∧ b = 1) ∨
  (a = 100 ∧ b = 9) ∨ (a = 225 ∧ b = 1) ∨ (a = 225 ∧ b = 4) ∨
  (a = 900 ∧ b = 1)


-- =============================================================================
-- SECTION 2: k = 24 -- NO SURVIVING SQUARE RATIOS (L(24) / 24 IS SQUAREFREE)
-- =============================================================================

private lemma no_sq_dvd_223092870 {p : ℕ} (hp2 : 2 ≤ p) (hp23 : p ≤ 23)
    (hdvd : p ^ 2 ∣ 223092870) : False := by
  interval_cases p <;> norm_num at hdvd

/-- Exact census obstruction for `k = 24`: since `L(24) = 5354228880 = 24 * 223092870`
and `223092870 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23` is squarefree, no integers
`A > B ≥ 1` satisfy `24 * A ^ 2 * B ^ 2 ∣ 5354228880`. -/
private theorem k24_no_square_ratios {A B : ℕ} (hB : 1 ≤ B) (hBA : B < A)
    (hdvd : 24 * A ^ 2 * B ^ 2 ∣ 5354228880) : False := by
  have hA2_dvd : A ^ 2 ∣ 223092870 := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨B ^ 2 * c, ?_⟩
    have h1 : 24 * 223092870 = 24 * (A ^ 2 * (B ^ 2 * c)) := by
      have h2 : 24 * 223092870 = 5354228880 := by norm_num
      rw [h2, hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  have hA2 : 2 ≤ A := by omega
  have hp : Nat.Prime A.minFac := Nat.minFac_prime (by omega)
  have hpdvdA : A.minFac ∣ A := Nat.minFac_dvd A
  have hp2 : A.minFac ^ 2 ∣ 223092870 := dvd_trans (pow_dvd_pow_of_dvd hpdvdA 2) hA2_dvd
  have hpdvdN : A.minFac ∣ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 := by
    have h1 : A.minFac ∣ A.minFac ^ 2 := dvd_pow_self A.minFac (by norm_num)
    have h2 : A.minFac ∣ 223092870 := dvd_trans h1 hp2
    rwa [show (223092870 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 by norm_num] at h2
  have hle23 : A.minFac ≤ 23 := by
    rcases hp.dvd_mul.mp hpdvdN with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · rcases hp.dvd_mul.mp h with h | h
              · rcases hp.dvd_mul.mp h with h | h
                · rcases hp.dvd_mul.mp h with h | h
                  · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
                  · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
                · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
              · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
            · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
          · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h
  exact no_sq_dvd_223092870 hp.two_le hle23 hp2


-- =============================================================================
-- SECTION 3: k = 22, ALL SQUARE RATIOS -- UNCONDITIONAL BOUND 2 * n + 23 < 904840970694263 * A
-- =============================================================================

/-- Centered `k = 22` polynomial `P22 t = ∏_{j=0}^{10} (t^2 - (2j+1)^2)` (`t = 2 * n + 23`). -/
private def P22 (t : ℤ) : ℤ :=
  (t ^ 2 - 1) * (t ^ 2 - 9) * (t ^ 2 - 25) * (t ^ 2 - 49) * (t ^ 2 - 81) * (t ^ 2 - 121) * (t ^ 2 - 169) * (t ^ 2 - 225) * (t ^ 2 - 289) * (t ^ 2 - 361) * (t ^ 2 - 441)

/-- Degree-11 Runge square polynomial for `k = 22` (`M22 = 256`). -/
private def Q22 (t : ℤ) : ℤ :=
  256 * t ^ 11 - 226688 * t ^ 9 + 67609696 * t ^ 7 - 8111362160 * t ^ 5 + 352497378310 * t ^ 3 - 6055670906453 * t

/-- Degree-10 Runge square remainder `R22 t = Q22 t ^ 2 - 65536 * P22 t`. -/
private def R22 (t : ℤ) : ℤ :=
  463278576995462272 * t ^ 10 - 216425162804858318080 * t ^ 8 + 31355359404386247301764 * t ^ 6 - 1470309582711394865435644 * t ^ 4 + 21668018076062298043697209 * t ^ 2 + 12389157521837708451840000

private def Q22_u (u : ℤ) : ℤ :=
  256 * u ^ 5 - 226688 * u ^ 4 + 67609696 * u ^ 3 - 8111362160 * u ^ 2 + 352497378310 * u - 6055670906453

private def R22_u (u : ℤ) : ℤ :=
  463278576995462272 * u ^ 5 - 216425162804858318080 * u ^ 4 + 31355359404386247301764 * u ^ 3 - 1470309582711394865435644 * u ^ 2 + 21668018076062298043697209 * u + 12389157521837708451840000

private def Q22_tail_u (u : ℤ) : ℤ :=
  67609696 * u ^ 3 - 8111362160 * u ^ 2 + 352497378310 * u - 6055670906453

private def R22_tail_u (u : ℤ) : ℤ :=
  31355359404386247301764 * u ^ 3 - 1470309582711394865435644 * u ^ 2 + 21668018076062298043697209 * u + 12389157521837708451840000

private def Q22_tail (t : ℤ) : ℤ :=
  67609696 * t ^ 7 - 8111362160 * t ^ 5 + 352497378310 * t ^ 3 - 6055670906453 * t

private def R22_tail (t : ℤ) : ℤ :=
  31355359404386247301764 * t ^ 6 - 1470309582711394865435644 * t ^ 4 + 21668018076062298043697209 * t ^ 2 + 12389157521837708451840000

private def p22_c1 (u : ℤ) : ℤ :=
  (u - 1) * (u - 9) * (u - 25) * (u - 49)

private def p22_c2 (u : ℤ) : ℤ :=
  (u - 81) * (u - 121) * (u - 169) * (u - 225)

private def p22_c3 (u : ℤ) : ℤ :=
  (u - 289) * (u - 361) * (u - 441)

private lemma p22_c1_eq (u : ℤ) :
    p22_c1 u = u ^ 4 - 84 * u ^ 3 + 1974 * u ^ 2 - 12916 * u + 11025 := by
  unfold p22_c1; ring

private lemma p22_c2_eq (u : ℤ) :
    p22_c2 u = u ^ 4 - 596 * u ^ 3 + 127414 * u ^ 2 - 11542644 * u + 372683025 := by
  unfold p22_c2; ring

private lemma p22_c3_eq (u : ℤ) :
    p22_c3 u = u ^ 3 - 1091 * u ^ 2 + 390979 * u - 46009089 := by
  unfold p22_c3; ring

private lemma P22_u_id (u : ℤ) :
    65536 * (p22_c1 u * p22_c2 u * p22_c3 u) + R22_u u = u * Q22_u u ^ 2 := by
  rw [p22_c1_eq, p22_c2_eq, p22_c3_eq]
  unfold Q22_u R22_u; ring

private lemma prod_range_11_even_eq (t : ℤ) :
    ∏ j ∈ range 11, (t ^ 2 - (2 * (j : ℤ) + 1) ^ 2) = P22 t := by
  unfold P22
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-- Exact Runge square identity for `k = 22`: `65536 * P22 t + R22 t = Q22 t ^ 2`. -/
private lemma P22_add_R22_eq_Q22_sq (t : ℤ) : 65536 * P22 t + R22 t = Q22 t ^ 2 := by
  have hu := P22_u_id (t ^ 2)
  have hP : P22 t = p22_c1 (t ^ 2) * p22_c2 (t ^ 2) * p22_c3 (t ^ 2) := by
    unfold P22 p22_c1 p22_c2 p22_c3; ac_rfl
  have hQ : Q22 t = t * Q22_u (t ^ 2) := by unfold Q22 Q22_u; ring
  have hR : R22 t = R22_u (t ^ 2) := by unfold R22 R22_u; ring
  have hsq : (t * Q22_u (t ^ 2)) ^ 2 = t ^ 2 * Q22_u (t ^ 2) ^ 2 := by ring
  rw [hP, hQ, hR, hsq, hu]

private lemma k22_sq_ge {t : ℤ} (ht : 23 ≤ t) : 500 ≤ t ^ 2 := by
  have h1 : (23 : ℤ) ^ 2 ≤ t ^ 2 := int_pow_le_pow_left (by norm_num) ht 2
  have h2 : (23 : ℤ) ^ 2 = 529 := by norm_num
  omega

private lemma Q22_pos_shift (s : ℤ) :
    Q22_u (s + 500) =
      (((((256) * s + 413312) * s + 254233696) * s + 73271181840) * s + 9604407218310) * s + 425564478248547 := by
  unfold Q22_u; ring

private lemma Q22_pos_u {u : ℤ} (hu : 500 ≤ u) : 0 < Q22_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, Q22_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R22_pos_shift (s : ℤ) :
    R22_u (s + 500) =
      (((((463278576995462272) * s + 941771279683797361920) * s + 756701476283325291141764) * s + 300023206560908338967210356) * s + 58629851897307153868931053209) * s + 4513571783870536303091889444500 := by
  unfold R22_u; ring

private lemma R22_pos_u {u : ℤ} (hu : 500 ≤ u) : 0 < R22_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, R22_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q22_lt_lead_shift (s : ℤ) :
    256 * (s + 500) ^ 5 - Q22_u (s + 500) =
      ((((226688) * s + 385766304) * s + 246728818160) * s + 70395592781690) * s + 7574435521751453 := by
  unfold Q22_u; ring

private lemma Q22_lt_lead_u {u : ℤ} (hu : 500 ≤ u) : 0 < 256 * u ^ 5 - Q22_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, Q22_lt_lead_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R22_lt_lead_shift (s : ℤ) :
    463278576995462272 * (s + 500) ^ 5 - R22_u (s + 500) =
      ((((216425162804858318080) * s + 401494966205330388858236) * s + 279075014683419501032789644) * s + 86144703413774806131068946791) * s + 9963883747237659696908110555500 := by
  unfold R22_u; ring

private lemma R22_lt_lead_u {u : ℤ} (hu : 500 ≤ u) : 0 < 463278576995462272 * u ^ 5 - R22_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, R22_lt_lead_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q22_tail_pos_shift (s : ℤ) :
    Q22_tail_u (s + 500) =
      (((67609696) * s + 93303181840) * s + 42948407218310) * s + 6593564478248547 := by
  unfold Q22_tail_u; ring

private lemma Q22_tail_pos_u {u : ℤ} (hu : 500 ≤ u) : 0 < Q22_tail_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, Q22_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R22_tail_pos_shift (s : ℤ) :
    R22_tail_u (s + 500) =
      (((31355359404386247301764) * s + 45562729523867976087210356) * s + 22067877988654352908931053209) * s + 3562688928065985183091889444500 := by
  unfold R22_tail_u; ring

private lemma R22_tail_pos_u {u : ℤ} (hu : 500 ≤ u) : 0 < R22_tail_u u := by
  have hs : 0 ≤ u - 500 := by omega
  have heq : u = (u - 500) + 500 := by omega
  rw [heq, R22_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q22_pos {t : ℤ} (ht : 23 ≤ t) : 0 < Q22 t := by
  have hQ : Q22 t = t * Q22_u (t ^ 2) := by unfold Q22 Q22_u; ring
  rw [hQ]; exact mul_pos (by omega) (Q22_pos_u (k22_sq_ge ht))

private lemma R22_pos {t : ℤ} (ht : 23 ≤ t) : 0 < R22 t := by
  have hR : R22 t = R22_u (t ^ 2) := by unfold R22 R22_u; ring
  rw [hR]; exact R22_pos_u (k22_sq_ge ht)

private lemma Q22_lt_lead {t : ℤ} (ht : 23 ≤ t) : Q22 t < 256 * t ^ 11 := by
  have hdiff : 256 * t ^ 11 - Q22 t = t * (256 * (t ^ 2) ^ 5 - Q22_u (t ^ 2)) := by
    unfold Q22 Q22_u; ring
  have hpos : 0 < 256 * t ^ 11 - Q22 t := by
    rw [hdiff]; exact mul_pos (by omega) (Q22_lt_lead_u (k22_sq_ge ht))
  omega

private lemma R22_lt_lead {t : ℤ} (ht : 23 ≤ t) : R22 t < 463278576995462272 * t ^ 10 := by
  have hdiff : 463278576995462272 * t ^ 10 - R22 t = 463278576995462272 * (t ^ 2) ^ 5 - R22_u (t ^ 2) := by
    unfold R22 R22_u; ring
  have hpos : 0 < 463278576995462272 * t ^ 10 - R22 t := by
    rw [hdiff]; exact R22_lt_lead_u (k22_sq_ge ht)
  omega

private lemma Q22_tail_pos {t : ℤ} (ht : 23 ≤ t) : 0 < Q22_tail t := by
  have hT : Q22_tail t = t * Q22_tail_u (t ^ 2) := by unfold Q22_tail Q22_tail_u; ring
  rw [hT]; exact mul_pos (by omega) (Q22_tail_pos_u (k22_sq_ge ht))

private lemma R22_tail_pos {t : ℤ} (ht : 23 ≤ t) : 0 < R22_tail t := by
  have hT : R22_tail t = R22_tail_u (t ^ 2) := by unfold R22_tail R22_tail_u; ring
  rw [hT]; exact R22_tail_pos_u (k22_sq_ge ht)

private lemma k22_scale_id (C p q r : ℤ) (h : 65536 * p + r = q ^ 2) :
    65536 * (C ^ 2 * p) + C ^ 2 * r = (C * q) ^ 2 := by
  have h1 : C ^ 2 * (65536 * p + r) = (C * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k22_Q_scaled_id (A x : ℤ) :
    10 * A * Q22 x - (10 * A - 1) * (256 * x ^ 11) =
      256 * x ^ 11 - 2266880 * A * x ^ 9 + 10 * A * Q22_tail x := by
  unfold Q22 Q22_tail; ring

private lemma k22_R_scaled_id (A x : ℤ) :
    10 * A * R22 x - (10 * A - 1) * (463278576995462272 * x ^ 10) =
      463278576995462272 * x ^ 10 - 2164251628048583180800 * A * x ^ 8 + 10 * A * R22_tail x := by
  unfold R22 R22_tail; ring

private lemma k22_Q_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 904840970694263 * A ≤ x) :
    (10 * A - 1) * (256 * x ^ 11) < 10 * A * Q22 x := by
  have hx0 : 904840970694263 ≤ x := by
    have h1 : 904840970694263 * 1 ≤ 904840970694263 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < Q22_tail x := Q22_tail_pos (by omega)
  have hdom : 2266880 * A < 256 * x ^ 2 := by
    have hx2 : 904840970694263 * (904840970694263 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdomP : 2266880 * A * x ^ 9 < 256 * x ^ 11 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 9)
    have h2 : (256 * x ^ 2) * x ^ 9 = 256 * x ^ 11 := by ring
    have h3 : (2266880 * A) * x ^ 9 = 2266880 * A * x ^ 9 := by ring
    omega
  have hAtail : 0 < 10 * A * Q22_tail x := mul_pos (by omega) htail
  have hid := k22_Q_scaled_id A x
  omega

private lemma k22_R_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 904840970694263 * A ≤ x) :
    (10 * A - 1) * (463278576995462272 * x ^ 10) < 10 * A * R22 x := by
  have hx0 : 904840970694263 ≤ x := by
    have h1 : 904840970694263 * 1 ≤ 904840970694263 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < R22_tail x := R22_tail_pos (by omega)
  have hdom : 2164251628048583180800 * A < 463278576995462272 * x ^ 2 := by
    have hx2 : 904840970694263 * (904840970694263 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdomP : 2164251628048583180800 * A * x ^ 8 < 463278576995462272 * x ^ 10 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 8)
    have h2 : (463278576995462272 * x ^ 2) * x ^ 8 = 463278576995462272 * x ^ 10 := by ring
    have h3 : (2164251628048583180800 * A) * x ^ 8 = 2164251628048583180800 * A * x ^ 8 := by ring
    omega
  have hAtail : 0 < 10 * A * R22_tail x := mul_pos (by omega) htail
  have hid := k22_R_scaled_id A x
  omega

private lemma k22_sand_id (C x : ℤ) :
    2 * (C * Q22 x) - 1 =
      512 * C * x ^ 11 - 453376 * C * x ^ 9 + 2 * C * Q22_tail x - 1 := by
  unfold Q22 Q22_tail; ring

private lemma k22_sandwich {C x : ℤ} (hC : 1 ≤ C) (hx : 904840970694263 * C ≤ x) :
    (C * Q22 x - 1) ^ 2 < 65536 * (C ^ 2 * P22 x) ∧
      65536 * (C ^ 2 * P22 x) < (C * Q22 x) ^ 2 := by
  have hx0 : 904840970694263 ≤ x := by
    have h1 : 904840970694263 * 1 ≤ 904840970694263 * C := mul_le_mul_of_nonneg_left hC (by norm_num)
    omega
  have hQ : 1 ≤ Q22 x := by have := Q22_pos (by linarith); omega
  have hR : 0 < R22 x := R22_pos (by omega)
  have hid := k22_scale_id C (P22 x) (Q22 x) (R22 x) (P22_add_R22_eq_Q22_sq x)
  have hC2R_pos : 0 < C ^ 2 * R22 x := mul_pos (int_pow_pos (by omega) 2) hR
  have hRlt : C ^ 2 * R22 x < 463278576995462272 * C ^ 2 * x ^ 10 := by
    have h1 := mul_lt_mul_of_pos_left (R22_lt_lead (t := x) (by linarith)) (int_pow_pos (by omega : 0 < C) 2)
    have h2 : C ^ 2 * (463278576995462272 * x ^ 10) = 463278576995462272 * C ^ 2 * x ^ 10 := by ring
    omega
  have hstep1 : 463278576995462656 * C ^ 2 * x ^ 10 ≤ 512 * C * x ^ 11 := by
    have h1 : (512 * C * x ^ 10) * (904840970694263 * C) ≤ (512 * C * x ^ 10) * x :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by omega) (int_pow_nonneg (by omega) 10))
    have h2 : (512 * C * x ^ 10) * (904840970694263 * C) = 463278576995462656 * C ^ 2 * x ^ 10 := by ring
    have h3 : (512 * C * x ^ 10) * x = 512 * C * x ^ 11 := by ring
    omega
  have hgap0 : 453376 * x ^ 9 + 1 < 384 * x ^ 10 := by
    have hxp : 1 ≤ x ^ 9 := by have := int_pow_pos (by omega : 0 < x) 9; omega
    have hlin : 453377 < 384 * x := by omega
    have hmul := mul_lt_mul_of_pos_right hlin (int_pow_pos (by omega : 0 < x) 9)
    have hrw : (384 * x) * x ^ 9 = 384 * x ^ 10 := by ring
    omega
  have hgapC : 453376 * C * x ^ 9 + 1 < 384 * C ^ 2 * x ^ 10 := by
    have h1 : C * (453376 * x ^ 9 + 1) < C * (384 * x ^ 10) :=
      mul_lt_mul_of_pos_left hgap0 (by omega)
    have hpos : 0 < C * (384 * x ^ 10) :=
      mul_pos (by omega) (mul_pos (by norm_num) (int_pow_pos (by omega) 10))
    have h2 : 1 * (C * (384 * x ^ 10)) ≤ C * (C * (384 * x ^ 10)) :=
      mul_le_mul_of_nonneg_right hC (le_of_lt hpos)
    have h3 : C * (C * (384 * x ^ 10)) = 384 * C ^ 2 * x ^ 10 := by ring
    have h4 : C * (453376 * x ^ 9 + 1) = 453376 * C * x ^ 9 + C := by ring
    omega
  have htail : 0 < 2 * C * Q22_tail x := mul_pos (by omega) (Q22_tail_pos (by omega))
  have hsand := k22_sand_id C x
  have hsq := sq_sub_one_id (C * Q22 x)
  exact ⟨by linarith, by linarith⟩

private lemma k22_ratio_pow_id1 (A : ℤ) :
    ((10 * A) ^ 2 * (A - 1)) ^ 9 * ((10 * A) * (A - 1)) ^ 3 =
      (10 * A) ^ 21 * (A - 1) ^ 12 := by ring

private lemma k22_ratio_pow_id2 (A : ℤ) :
    ((10 * A - 1) ^ 2 * A) ^ 9 * ((10 * A - 1) * A) ^ 3 =
      (10 * A - 1) ^ 21 * A ^ 12 := by ring

private lemma k22_ratio_gap {A B : ℤ} (hB : 1 ≤ B) (hBA : B < A) :
    (10 * A) ^ 21 * B ^ 12 < (10 * A - 1) ^ 21 * A ^ 12 := by
  have hA2 : 2 ≤ A := by omega
  have hBpow : B ^ 12 ≤ (A - 1) ^ 12 := int_pow_le_pow_left (by omega) (by omega) 12
  have h1 : (10 * A) ^ 2 * (A - 1) < (10 * A - 1) ^ 2 * A := by
    have := ratio_g1 A; nlinarith
  have h2 : (10 * A) * (A - 1) < (10 * A - 1) * A := by
    have := ratio_g2 A; omega
  have h1p := int_pow_lt_pow_left (mul_nonneg (int_pow_nonneg (by omega) 2) (by omega)) h1 (d := 9) (by omega)
  have h2p := int_pow_lt_pow_left (mul_nonneg (by omega) (by omega)) h2 (d := 3) (by omega)
  have hmul1 : ((10 * A) ^ 2 * (A - 1)) ^ 9 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 9 * ((10 * A) * (A - 1)) ^ 3 :=
    mul_lt_mul_of_pos_right h1p (int_pow_pos (mul_pos (by omega) (by omega)) 3)
  have hmul2 : ((10 * A - 1) ^ 2 * A) ^ 9 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 9 * ((10 * A - 1) * A) ^ 3 :=
    mul_lt_mul_of_pos_left h2p (int_pow_pos (mul_pos (int_pow_pos (by omega) 2) (by omega)) 9)
  have hlt := lt_trans hmul1 hmul2
  rw [k22_ratio_pow_id1, k22_ratio_pow_id2] at hlt
  have hBle : (10 * A) ^ 21 * B ^ 12 ≤ (10 * A) ^ 21 * (A - 1) ^ 12 :=
    mul_le_mul_of_nonneg_left hBpow (int_pow_nonneg (by omega) 21)
  exact lt_of_le_of_lt hBle hlt

private lemma k22_pow_id1 (L v : ℤ) : (L * v ^ 10) ^ 11 = L ^ 11 * v ^ 110 := by ring
private lemma k22_pow_id2 (A B q v : ℤ) :
    ((10 * A - 1) * (256 * v ^ 11)) ^ 10 * B ^ 10 = (10 * A - 1) ^ 10 * 256 ^ 10 * B ^ 10 * v ^ 110 ∧
    (10 * A * q) ^ 10 * B ^ 10 = (10 * A) ^ 10 * (B * q) ^ 10 := ⟨by ring, by ring⟩
private lemma k22_pow_id3 (A u : ℤ) :
    (10 * A) ^ 10 * (A * (256 * u ^ 11)) ^ 10 = (10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * u ^ 110 := by ring
private lemma k22_pow_id4 (A L u r : ℤ) :
    ((10 * A - 1) * (L * u ^ 10)) ^ 11 = (10 * A - 1) ^ 11 * L ^ 11 * u ^ 110 ∧
    (10 * A * r) ^ 11 = (10 * A) ^ 11 * r ^ 11 := ⟨by ring, by ring⟩
private lemma k22_chain_id1 (A B r : ℤ) :
    (10 * A - 1) ^ 21 * (256 ^ 10 * (B ^ 2 * r) ^ 11) =
      ((10 * A - 1) ^ 21 * 256 ^ 10 * B ^ 22) * r ^ 11 := by ring
private lemma k22_chain_id2 (A B L v : ℤ) :
    ((10 * A - 1) ^ 21 * 256 ^ 10 * B ^ 22) * (L ^ 11 * v ^ 110) =
      ((10 * A - 1) ^ 11 * L ^ 11 * B ^ 12) * ((10 * A - 1) ^ 10 * 256 ^ 10 * B ^ 10 * v ^ 110) := by ring
private lemma k22_chain_id3 (A B L u : ℤ) :
    ((10 * A - 1) ^ 11 * L ^ 11 * B ^ 12) * ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * u ^ 110) =
      ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * B ^ 12) * ((10 * A - 1) ^ 11 * L ^ 11 * u ^ 110) := by ring
private lemma k22_chain_id4 (A B r : ℤ) :
    ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * B ^ 12) * ((10 * A) ^ 11 * r ^ 11) =
      ((10 * A) ^ 21 * B ^ 12) * (A ^ 10 * 256 ^ 10 * r ^ 11) := by ring
private lemma k22_chain_id5 (A r : ℤ) :
    ((10 * A - 1) ^ 21 * A ^ 12) * (A ^ 10 * 256 ^ 10 * r ^ 11) =
      (10 * A - 1) ^ 21 * (256 ^ 10 * (A ^ 2 * r) ^ 11) := by ring

private lemma k22_core {A B u v : ℤ}
    (hB : 1 ≤ B) (hBA : B < A) (hu : 904840970694263 * A ≤ u) (huv : u < v)
    (heq : B ^ 2 * P22 v = A ^ 2 * P22 u) : False := by
  have hA : 1 ≤ A := by omega
  have hu0 : 904840970694263 ≤ u := by
    have h1 : 904840970694263 * 1 ≤ 904840970694263 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have hvA : 904840970694263 * A ≤ v := by omega
  have hvB : 904840970694263 * B ≤ v := by
    have h1 : 904840970694263 * B ≤ 904840970694263 * A := mul_le_mul_of_nonneg_left (le_of_lt hBA) (by norm_num)
    omega
  have hv0 : 904840970694263 ≤ v := by omega
  have hQu_pos : 0 < Q22 u := Q22_pos (by linarith)
  have hQv_pos : 0 < Q22 v := Q22_pos (by linarith)
  have hRu_pos : 0 < R22 u := R22_pos (by omega)
  have hRv_pos : 0 < R22 v := R22_pos (by omega)
  obtain ⟨hAlo, hAhi⟩ := k22_sandwich hA hu
  obtain ⟨hBlo, hBhi⟩ := k22_sandwich hB hvB
  have hM2 : 65536 * (B ^ 2 * P22 v) = 65536 * (A ^ 2 * P22 u) :=
    congrArg (fun z => 65536 * z) heq
  rw [hM2] at hBlo hBhi
  have hAQ1 : 1 ≤ A * Q22 u := by have := mul_pos (by omega : 0 < A) hQu_pos; omega
  have hBQ1 : 1 ≤ B * Q22 v := by have := mul_pos (by omega : 0 < B) hQv_pos; omega
  have hQeq : A * Q22 u = B * Q22 v :=
    runge_square_squeeze_eq hAQ1 hBQ1 hAlo hAhi hBlo hBhi
  have hReq : A ^ 2 * R22 u = B ^ 2 * R22 v := by
    have h1 := k22_scale_id A (P22 u) (Q22 u) (R22 u) (P22_add_R22_eq_Q22_sq u)
    have h2 := k22_scale_id B (P22 v) (Q22 v) (R22 v) (P22_add_R22_eq_Q22_sq v)
    have hsq : (A * Q22 u) ^ 2 = (B * Q22 v) ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hRv_pow : R22 v ^ 11 < 463278576995462272 ^ 11 * v ^ 110 := by
    have h0 := int_pow_lt_pow_left (le_of_lt hRv_pos) (R22_lt_lead (t := v) (by linarith)) (d := 11) (by omega)
    rw [k22_pow_id1] at h0; exact h0
  have hQv_pow : (10 * A - 1) ^ 10 * 256 ^ 10 * B ^ 10 * v ^ 110 <
      (10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * u ^ 110 := by
    have h1 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 11)))
      (k22_Q_lower_scaled hA hvA) (d := 10) (by omega)
    have h2 : ((10 * A - 1) * (256 * v ^ 11)) ^ 10 * B ^ 10 < (10 * A * Q22 v) ^ 10 * B ^ 10 :=
      mul_lt_mul_of_pos_right h1 (int_pow_pos (by omega) 10)
    obtain ⟨hp1, hp2⟩ := k22_pow_id2 A B (Q22 v) v
    rw [hp1, hp2, ← hQeq] at h2
    have h3 : A * Q22 u < A * (256 * u ^ 11) := mul_lt_mul_of_pos_left (Q22_lt_lead (by omega)) (by omega)
    have h4 := int_pow_lt_pow_left (mul_nonneg (by omega) (le_of_lt hQu_pos)) h3 (d := 10) (by omega)
    have h5 : (10 * A) ^ 10 * (A * Q22 u) ^ 10 < (10 * A) ^ 10 * (A * (256 * u ^ 11)) ^ 10 :=
      mul_lt_mul_of_pos_left h4 (int_pow_pos (by omega) 10)
    rw [k22_pow_id3] at h5
    exact lt_trans h2 h5
  have hRu_pow : (10 * A - 1) ^ 11 * 463278576995462272 ^ 11 * u ^ 110 < (10 * A) ^ 11 * R22 u ^ 11 := by
    have h0 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 10)))
      (k22_R_lower_scaled hA hu) (d := 11) (by omega)
    obtain ⟨hp1, hp2⟩ := k22_pow_id4 A 463278576995462272 u (R22 u)
    rw [hp1, hp2] at h0; exact h0
  have hAB := k22_ratio_gap hB hBA
  have hchain : (10 * A - 1) ^ 21 * (256 ^ 10 * (B ^ 2 * R22 v) ^ 11) <
      (10 * A - 1) ^ 21 * (256 ^ 10 * (A ^ 2 * R22 u) ^ 11) := by
    calc
      (10 * A - 1) ^ 21 * (256 ^ 10 * (B ^ 2 * R22 v) ^ 11)
          = ((10 * A - 1) ^ 21 * 256 ^ 10 * B ^ 22) * R22 v ^ 11 := k22_chain_id1 A B (R22 v)
      _ < ((10 * A - 1) ^ 21 * 256 ^ 10 * B ^ 22) * (463278576995462272 ^ 11 * v ^ 110) :=
          mul_lt_mul_of_pos_left hRv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 21) (int_pow_pos (by norm_num) 10)) (int_pow_pos (by omega) 22))
      _ = ((10 * A - 1) ^ 11 * 463278576995462272 ^ 11 * B ^ 12) *
            ((10 * A - 1) ^ 10 * 256 ^ 10 * B ^ 10 * v ^ 110) := k22_chain_id2 A B 463278576995462272 v
      _ < ((10 * A - 1) ^ 11 * 463278576995462272 ^ 11 * B ^ 12) *
            ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * u ^ 110) :=
          mul_lt_mul_of_pos_left hQv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 11) (int_pow_pos (by norm_num) 11)) (int_pow_pos (by omega) 12))
      _ = ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * B ^ 12) *
            ((10 * A - 1) ^ 11 * 463278576995462272 ^ 11 * u ^ 110) := k22_chain_id3 A B 463278576995462272 u
      _ < ((10 * A) ^ 10 * A ^ 10 * 256 ^ 10 * B ^ 12) * ((10 * A) ^ 11 * R22 u ^ 11) :=
          mul_lt_mul_of_pos_left hRu_pow
            (mul_pos (mul_pos (mul_pos (int_pow_pos (by omega) 10) (int_pow_pos (by omega) 10))
              (by norm_num)) (int_pow_pos (by omega) 12))
      _ = ((10 * A) ^ 21 * B ^ 12) * (A ^ 10 * 256 ^ 10 * R22 u ^ 11) := k22_chain_id4 A B (R22 u)
      _ < ((10 * A - 1) ^ 21 * A ^ 12) * (A ^ 10 * 256 ^ 10 * R22 u ^ 11) :=
          mul_lt_mul_of_pos_right hAB
            (mul_pos (mul_pos (int_pow_pos (by omega) 10) (int_pow_pos (by norm_num) 10)) (int_pow_pos hRu_pos 11))
      _ = (10 * A - 1) ^ 21 * (256 ^ 10 * (A ^ 2 * R22 u) ^ 11) := k22_chain_id5 A (R22 u)
  rw [hReq] at hchain
  exact lt_irrefl _ hchain

/-- Unconditional Runge height bound for `k = 22` covering all square ratios (`1 ≤ B < A`):
if `B ^ 2 * ∏ Ioc m (m+22) = A ^ 2 * ∏ Ioc n (n+22)` with `n < m`,
then `2 * n + 23 < 904840970694263 * A`. -/
private theorem k22_square_ratio_runge_bound {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 22), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 22), i) :
    2 * n + 23 < 904840970694263 * A := by
  by_contra hge
  have hcast : ((B : ℤ) ^ 2) * ((∏ i ∈ Ioc m (m + 22), i : ℕ) : ℤ) =
      ((A : ℤ) ^ 2) * ((∏ i ∈ Ioc n (n + 22), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 22, nat_cast_prod_Ioc n 22] at hcast
  have hm_eq := prod_Ioc_even_centered 11 m
  have hn_eq := prod_Ioc_even_centered 11 n
  rw [show (2 * 11 : ℕ) = 22 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 22 * ∏ i ∈ Ioc m (m + 22), (i : ℤ) = P22 (2 * (m : ℤ) + 23) := by
    rw [hm_eq, ← prod_range_11_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 22 * ∏ i ∈ Ioc n (n + 22), (i : ℤ) = P22 (2 * (n : ℤ) + 23) := by
    rw [hn_eq, ← prod_range_11_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : (B : ℤ) ^ 2 * P22 (2 * (m : ℤ) + 23) =
      (A : ℤ) ^ 2 * P22 (2 * (n : ℤ) + 23) := by
    rw [← hPm, ← hPn]
    calc
      (B : ℤ) ^ 2 * ((2 : ℤ) ^ 22 * ∏ i ∈ Ioc m (m + 22), (i : ℤ))
          = (2 : ℤ) ^ 22 * ((B : ℤ) ^ 2 * ∏ i ∈ Ioc m (m + 22), (i : ℤ)) := by ring
      _ = (2 : ℤ) ^ 22 * ((A : ℤ) ^ 2 * ∏ i ∈ Ioc n (n + 22), (i : ℤ)) := by rw [hcast]
      _ = (A : ℤ) ^ 2 * ((2 : ℤ) ^ 22 * ∏ i ∈ Ioc n (n + 22), (i : ℤ)) := by ring
  have hu : (904840970694263 : ℤ) * (A : ℤ) ≤ 2 * (n : ℤ) + 23 := by
    have : 904840970694263 * A ≤ 2 * n + 23 := by omega
    exact_mod_cast this
  exact k22_core (by omega) (by omega) hu (by omega) hPeq

/-- Uniform specialization of `k22_square_ratio_runge_bound` to all 4 surviving
square ratios for `k = 22` (`max A = 6`): `2 * n + 23 < 5429045824165578`. -/
private theorem k22_four_square_ratios_runge_bound {a b n m : ℕ}
    (hrat : isFourSquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 22), i = a * ∏ i ∈ Finset.Ioc n (n + 22), i) :
    2 * n + 23 < 5429045824165578 := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := k22_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k22_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k22_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) hnm heq; omega
  · have h := k22_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) hnm heq; omega

-- =============================================================================
-- SECTION 4: k = 26, ALL SQUARE RATIOS -- UNCONDITIONAL BOUND 2 * n + 27 < 7795401885802394663 * A
-- =============================================================================

/-- Centered `k = 26` polynomial `P26 t = ∏_{j=0}^{12} (t^2 - (2j+1)^2)` (`t = 2 * n + 27`). -/
private def P26 (t : ℤ) : ℤ :=
  (t ^ 2 - 1) * (t ^ 2 - 9) * (t ^ 2 - 25) * (t ^ 2 - 49) * (t ^ 2 - 81) * (t ^ 2 - 121) * (t ^ 2 - 169) * (t ^ 2 - 225) * (t ^ 2 - 289) * (t ^ 2 - 361) * (t ^ 2 - 441) * (t ^ 2 - 529) * (t ^ 2 - 625)

/-- Degree-13 Runge square polynomial for `k = 26` (`M26 = 1024`). -/
private def Q26 (t : ℤ) : ℤ :=
  1024 * t ^ 13 - 1497600 * t ^ 11 + 792455040 * t ^ 9 - 188124705600 * t ^ 7 + 20028771074520 * t ^ 5 - 859585724981100 * t ^ 3 - 4009810177363845 * t

/-- Degree-12 Runge square remainder `R26 t = Q26 t ^ 2 - 1048576 * P26 t`. -/
private def R26 (t : ℤ) : ℤ :=
  15964983062123304268800 * t ^ 12 - 13821296668035751044146880 * t ^ 10 + 4087252484066546468787380800 * t ^ 8 - 484777365548314371999490893024 * t ^ 6 + 21976983433881472068255902355000 * t ^ 4 - 63516744296835254702411020575975 * t ^ 2 + 65538643290521477710233600000000

private def Q26_u (u : ℤ) : ℤ :=
  1024 * u ^ 6 - 1497600 * u ^ 5 + 792455040 * u ^ 4 - 188124705600 * u ^ 3 + 20028771074520 * u ^ 2 - 859585724981100 * u - 4009810177363845

private def R26_u (u : ℤ) : ℤ :=
  15964983062123304268800 * u ^ 6 - 13821296668035751044146880 * u ^ 5 + 4087252484066546468787380800 * u ^ 4 - 484777365548314371999490893024 * u ^ 3 + 21976983433881472068255902355000 * u ^ 2 - 63516744296835254702411020575975 * u + 65538643290521477710233600000000

private def Q26_tail_u (u : ℤ) : ℤ :=
  792455040 * u ^ 4 - 188124705600 * u ^ 3 + 20028771074520 * u ^ 2 - 859585724981100 * u - 4009810177363845

private def R26_tail_u (u : ℤ) : ℤ :=
  4087252484066546468787380800 * u ^ 4 - 484777365548314371999490893024 * u ^ 3 + 21976983433881472068255902355000 * u ^ 2 - 63516744296835254702411020575975 * u + 65538643290521477710233600000000

private def Q26_tail (t : ℤ) : ℤ :=
  792455040 * t ^ 9 - 188124705600 * t ^ 7 + 20028771074520 * t ^ 5 - 859585724981100 * t ^ 3 - 4009810177363845 * t

private def R26_tail (t : ℤ) : ℤ :=
  4087252484066546468787380800 * t ^ 8 - 484777365548314371999490893024 * t ^ 6 + 21976983433881472068255902355000 * t ^ 4 - 63516744296835254702411020575975 * t ^ 2 + 65538643290521477710233600000000

private def p26_c1 (u : ℤ) : ℤ :=
  (u - 1) * (u - 9) * (u - 25) * (u - 49)

private def p26_c2 (u : ℤ) : ℤ :=
  (u - 81) * (u - 121) * (u - 169) * (u - 225)

private def p26_c3 (u : ℤ) : ℤ :=
  (u - 289) * (u - 361) * (u - 441) * (u - 529) * (u - 625)

private lemma p26_c1_eq (u : ℤ) :
    p26_c1 u = u ^ 4 - 84 * u ^ 3 + 1974 * u ^ 2 - 12916 * u + 11025 := by
  unfold p26_c1; ring

private lemma p26_c2_eq (u : ℤ) :
    p26_c2 u = u ^ 4 - 596 * u ^ 3 + 127414 * u ^ 2 - 11542644 * u + 372683025 := by
  unfold p26_c2; ring

private lemma p26_c3_eq (u : ℤ) :
    p26_c3 u = u ^ 5 - 2245 * u ^ 4 + 1980618 * u ^ 3 - 857910730 * u ^ 2 + 182361920581 * u - 15211755050625 := by
  unfold p26_c3; ring

private lemma P26_u_id (u : ℤ) :
    1048576 * (p26_c1 u * p26_c2 u * p26_c3 u) + R26_u u = u * Q26_u u ^ 2 := by
  rw [p26_c1_eq, p26_c2_eq, p26_c3_eq]
  unfold Q26_u R26_u; ring

private lemma prod_range_13_even_eq (t : ℤ) :
    ∏ j ∈ range 13, (t ^ 2 - (2 * (j : ℤ) + 1) ^ 2) = P26 t := by
  unfold P26
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-- Exact Runge square identity for `k = 26`: `1048576 * P26 t + R26 t = Q26 t ^ 2`. -/
private lemma P26_add_R26_eq_Q26_sq (t : ℤ) : 1048576 * P26 t + R26 t = Q26 t ^ 2 := by
  have hu := P26_u_id (t ^ 2)
  have hP : P26 t = p26_c1 (t ^ 2) * p26_c2 (t ^ 2) * p26_c3 (t ^ 2) := by
    unfold P26 p26_c1 p26_c2 p26_c3; ac_rfl
  have hQ : Q26 t = t * Q26_u (t ^ 2) := by unfold Q26 Q26_u; ring
  have hR : R26 t = R26_u (t ^ 2) := by unfold R26 R26_u; ring
  have hsq : (t * Q26_u (t ^ 2)) ^ 2 = t ^ 2 * Q26_u (t ^ 2) ^ 2 := by ring
  rw [hP, hQ, hR, hsq, hu]

private lemma k26_sq_ge {t : ℤ} (ht : 25 ≤ t) : 600 ≤ t ^ 2 := by
  have h1 : (25 : ℤ) ^ 2 ≤ t ^ 2 := int_pow_le_pow_left (by norm_num) ht 2
  have h2 : (25 : ℤ) ^ 2 = 625 := by norm_num
  omega

private lemma Q26_pos_shift (s : ℤ) :
    Q26_u (s + 600) =
      ((((((1024) * s + 2188800) * s + 1829255040) * s + 746087390400) * s + 148947187394520) * s + 11994052076442900) * s + 80201116061176155 := by
  unfold Q26_u; ring

private lemma Q26_pos_u {u : ℤ} (hu : 600 ≤ u) : 0 < Q26_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, Q26_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R26_pos_shift (s : ℤ) :
    R26_u (s + 600) =
      ((((((15964983062123304268800) * s + 43652642355608144323533120) * s + 48834271015425136387866740800) * s + 28536687419655367835377455026976) * s + 9159769360841137218239854022911800) * s + 1526557711394759721544201278539504025) * s + 102987901344815920088454318455870415000 := by
  unfold R26_u; ring

private lemma R26_pos_u {u : ℤ} (hu : 600 ≤ u) : 0 < R26_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, R26_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q26_lt_lead_shift (s : ℤ) :
    1024 * (s + 600) ^ 6 - Q26_u (s + 600) =
      (((((1497600) * s + 3700344960) * s + 3677592609600) * s + 1841708812605480) * s + 465763387923557100) * s + 47695542883938823845 := by
  unfold Q26_u; ring

private lemma Q26_lt_lead_u {u : ℤ} (hu : 600 ≤ u) : 0 < 1024 * u ^ 6 - Q26_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, Q26_lt_lead_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R26_lt_lead_shift (s : ℤ) :
    15964983062123304268800 * (s + 600) ^ 6 - R26_u (s + 600) =
      (((((13821296668035751044146880) * s + 37376637520040706663653259200) * s + 40432039408717306605838544973024) * s + 21876157711926566280307345977088200) * s + 5922064786069489118107126721460495975) * s + 641874348401608963876678481544129585000 := by
  unfold R26_u; ring

private lemma R26_lt_lead_u {u : ℤ} (hu : 600 ≤ u) : 0 < 15964983062123304268800 * u ^ 6 - R26_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, R26_lt_lead_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q26_tail_pos_shift (s : ℤ) :
    Q26_tail_u (s + 600) =
      ((((792455040) * s + 1713767390400) * s + 1393107187394520) * s + 504681412076442900) * s + 68757833116061176155 := by
  unfold Q26_tail_u; ring

private lemma Q26_tail_pos_u {u : ℤ} (hu : 600 ≤ u) : 0 < Q26_tail_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, Q26_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R26_tail_pos_shift (s : ℤ) :
    R26_tail_u (s + 600) =
      ((((4087252484066546468787380800) * s + 9324628596211397153090223026976) * s + 7977843091030655975049914822911800) * s + 3034135454817677558500051518539504025) * s + 432869680504851037316182907255870415000 := by
  unfold R26_tail_u; ring

private lemma R26_tail_pos_u {u : ℤ} (hu : 600 ≤ u) : 0 < R26_tail_u u := by
  have hs : 0 ≤ u - 600 := by omega
  have heq : u = (u - 600) + 600 := by omega
  rw [heq, R26_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q26_pos {t : ℤ} (ht : 25 ≤ t) : 0 < Q26 t := by
  have hQ : Q26 t = t * Q26_u (t ^ 2) := by unfold Q26 Q26_u; ring
  rw [hQ]; exact mul_pos (by omega) (Q26_pos_u (k26_sq_ge ht))

private lemma R26_pos {t : ℤ} (ht : 25 ≤ t) : 0 < R26 t := by
  have hR : R26 t = R26_u (t ^ 2) := by unfold R26 R26_u; ring
  rw [hR]; exact R26_pos_u (k26_sq_ge ht)

private lemma Q26_lt_lead {t : ℤ} (ht : 25 ≤ t) : Q26 t < 1024 * t ^ 13 := by
  have hdiff : 1024 * t ^ 13 - Q26 t = t * (1024 * (t ^ 2) ^ 6 - Q26_u (t ^ 2)) := by
    unfold Q26 Q26_u; ring
  have hpos : 0 < 1024 * t ^ 13 - Q26 t := by
    rw [hdiff]; exact mul_pos (by omega) (Q26_lt_lead_u (k26_sq_ge ht))
  omega

private lemma R26_lt_lead {t : ℤ} (ht : 25 ≤ t) : R26 t < 15964983062123304268800 * t ^ 12 := by
  have hdiff : 15964983062123304268800 * t ^ 12 - R26 t = 15964983062123304268800 * (t ^ 2) ^ 6 - R26_u (t ^ 2) := by
    unfold R26 R26_u; ring
  have hpos : 0 < 15964983062123304268800 * t ^ 12 - R26 t := by
    rw [hdiff]; exact R26_lt_lead_u (k26_sq_ge ht)
  omega

private lemma Q26_tail_pos {t : ℤ} (ht : 25 ≤ t) : 0 < Q26_tail t := by
  have hT : Q26_tail t = t * Q26_tail_u (t ^ 2) := by unfold Q26_tail Q26_tail_u; ring
  rw [hT]; exact mul_pos (by omega) (Q26_tail_pos_u (k26_sq_ge ht))

private lemma R26_tail_pos {t : ℤ} (ht : 25 ≤ t) : 0 < R26_tail t := by
  have hT : R26_tail t = R26_tail_u (t ^ 2) := by unfold R26_tail R26_tail_u; ring
  rw [hT]; exact R26_tail_pos_u (k26_sq_ge ht)

private lemma k26_scale_id (C p q r : ℤ) (h : 1048576 * p + r = q ^ 2) :
    1048576 * (C ^ 2 * p) + C ^ 2 * r = (C * q) ^ 2 := by
  have h1 : C ^ 2 * (1048576 * p + r) = (C * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k26_Q_scaled_id (A x : ℤ) :
    10 * A * Q26 x - (10 * A - 1) * (1024 * x ^ 13) =
      1024 * x ^ 13 - 14976000 * A * x ^ 11 + 10 * A * Q26_tail x := by
  unfold Q26 Q26_tail; ring

private lemma k26_R_scaled_id (A x : ℤ) :
    10 * A * R26 x - (10 * A - 1) * (15964983062123304268800 * x ^ 12) =
      15964983062123304268800 * x ^ 12 - 138212966680357510441468800 * A * x ^ 10 + 10 * A * R26_tail x := by
  unfold R26 R26_tail; ring

private lemma k26_Q_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 7795401885802394663 * A ≤ x) :
    (10 * A - 1) * (1024 * x ^ 13) < 10 * A * Q26 x := by
  have hx0 : 7795401885802394663 ≤ x := by
    have h1 : 7795401885802394663 * 1 ≤ 7795401885802394663 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < Q26_tail x := Q26_tail_pos (by omega)
  have hdom : 14976000 * A < 1024 * x ^ 2 := by
    have hx2 : 7795401885802394663 * (7795401885802394663 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdomP : 14976000 * A * x ^ 11 < 1024 * x ^ 13 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 11)
    have h2 : (1024 * x ^ 2) * x ^ 11 = 1024 * x ^ 13 := by ring
    have h3 : (14976000 * A) * x ^ 11 = 14976000 * A * x ^ 11 := by ring
    omega
  have hAtail : 0 < 10 * A * Q26_tail x := mul_pos (by omega) htail
  have hid := k26_Q_scaled_id A x
  omega

private lemma k26_R_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 7795401885802394663 * A ≤ x) :
    (10 * A - 1) * (15964983062123304268800 * x ^ 12) < 10 * A * R26 x := by
  have hx0 : 7795401885802394663 ≤ x := by
    have h1 : 7795401885802394663 * 1 ≤ 7795401885802394663 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < R26_tail x := R26_tail_pos (by omega)
  have hdom : 138212966680357510441468800 * A < 15964983062123304268800 * x ^ 2 := by
    have hx2 : 7795401885802394663 * (7795401885802394663 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdomP : 138212966680357510441468800 * A * x ^ 10 < 15964983062123304268800 * x ^ 12 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 10)
    have h2 : (15964983062123304268800 * x ^ 2) * x ^ 10 = 15964983062123304268800 * x ^ 12 := by ring
    have h3 : (138212966680357510441468800 * A) * x ^ 10 = 138212966680357510441468800 * A * x ^ 10 := by ring
    omega
  have hAtail : 0 < 10 * A * R26_tail x := mul_pos (by omega) htail
  have hid := k26_R_scaled_id A x
  omega

private lemma k26_sand_id (C x : ℤ) :
    2 * (C * Q26 x) - 1 =
      2048 * C * x ^ 13 - 2995200 * C * x ^ 11 + 2 * C * Q26_tail x - 1 := by
  unfold Q26 Q26_tail; ring

private lemma k26_sandwich {C x : ℤ} (hC : 1 ≤ C) (hx : 7795401885802394663 * C ≤ x) :
    (C * Q26 x - 1) ^ 2 < 1048576 * (C ^ 2 * P26 x) ∧
      1048576 * (C ^ 2 * P26 x) < (C * Q26 x) ^ 2 := by
  have hx0 : 7795401885802394663 ≤ x := by
    have h1 : 7795401885802394663 * 1 ≤ 7795401885802394663 * C := mul_le_mul_of_nonneg_left hC (by norm_num)
    omega
  have hQ : 1 ≤ Q26 x := by have := Q26_pos (by linarith); omega
  have hR : 0 < R26 x := R26_pos (by omega)
  have hid := k26_scale_id C (P26 x) (Q26 x) (R26 x) (P26_add_R26_eq_Q26_sq x)
  have hC2R_pos : 0 < C ^ 2 * R26 x := mul_pos (int_pow_pos (by omega) 2) hR
  have hRlt : C ^ 2 * R26 x < 15964983062123304268800 * C ^ 2 * x ^ 12 := by
    have h1 := mul_lt_mul_of_pos_left (R26_lt_lead (t := x) (by linarith)) (int_pow_pos (by omega : 0 < C) 2)
    have h2 : C ^ 2 * (15964983062123304268800 * x ^ 12) = 15964983062123304268800 * C ^ 2 * x ^ 12 := by ring
    omega
  have hstep1 : 15964983062123304269824 * C ^ 2 * x ^ 12 ≤ 2048 * C * x ^ 13 := by
    have h1 : (2048 * C * x ^ 12) * (7795401885802394663 * C) ≤ (2048 * C * x ^ 12) * x :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by omega) (int_pow_nonneg (by omega) 12))
    have h2 : (2048 * C * x ^ 12) * (7795401885802394663 * C) = 15964983062123304269824 * C ^ 2 * x ^ 12 := by ring
    have h3 : (2048 * C * x ^ 12) * x = 2048 * C * x ^ 13 := by ring
    omega
  have hgap0 : 2995200 * x ^ 11 + 1 < 1024 * x ^ 12 := by
    have hxp : 1 ≤ x ^ 11 := by have := int_pow_pos (by omega : 0 < x) 11; omega
    have hlin : 2995201 < 1024 * x := by omega
    have hmul := mul_lt_mul_of_pos_right hlin (int_pow_pos (by omega : 0 < x) 11)
    have hrw : (1024 * x) * x ^ 11 = 1024 * x ^ 12 := by ring
    omega
  have hgapC : 2995200 * C * x ^ 11 + 1 < 1024 * C ^ 2 * x ^ 12 := by
    have h1 : C * (2995200 * x ^ 11 + 1) < C * (1024 * x ^ 12) :=
      mul_lt_mul_of_pos_left hgap0 (by omega)
    have hpos : 0 < C * (1024 * x ^ 12) :=
      mul_pos (by omega) (mul_pos (by norm_num) (int_pow_pos (by omega) 12))
    have h2 : 1 * (C * (1024 * x ^ 12)) ≤ C * (C * (1024 * x ^ 12)) :=
      mul_le_mul_of_nonneg_right hC (le_of_lt hpos)
    have h3 : C * (C * (1024 * x ^ 12)) = 1024 * C ^ 2 * x ^ 12 := by ring
    have h4 : C * (2995200 * x ^ 11 + 1) = 2995200 * C * x ^ 11 + C := by ring
    omega
  have htail : 0 < 2 * C * Q26_tail x := mul_pos (by omega) (Q26_tail_pos (by omega))
  have hsand := k26_sand_id C x
  have hsq := sq_sub_one_id (C * Q26 x)
  exact ⟨by linarith, by linarith⟩

private lemma k26_ratio_pow_id1 (A : ℤ) :
    ((10 * A) ^ 2 * (A - 1)) ^ 11 * ((10 * A) * (A - 1)) ^ 3 =
      (10 * A) ^ 25 * (A - 1) ^ 14 := by ring

private lemma k26_ratio_pow_id2 (A : ℤ) :
    ((10 * A - 1) ^ 2 * A) ^ 11 * ((10 * A - 1) * A) ^ 3 =
      (10 * A - 1) ^ 25 * A ^ 14 := by ring

private lemma k26_ratio_gap {A B : ℤ} (hB : 1 ≤ B) (hBA : B < A) :
    (10 * A) ^ 25 * B ^ 14 < (10 * A - 1) ^ 25 * A ^ 14 := by
  have hA2 : 2 ≤ A := by omega
  have hBpow : B ^ 14 ≤ (A - 1) ^ 14 := int_pow_le_pow_left (by omega) (by omega) 14
  have h1 : (10 * A) ^ 2 * (A - 1) < (10 * A - 1) ^ 2 * A := by
    have := ratio_g1 A; nlinarith
  have h2 : (10 * A) * (A - 1) < (10 * A - 1) * A := by
    have := ratio_g2 A; omega
  have h1p := int_pow_lt_pow_left (mul_nonneg (int_pow_nonneg (by omega) 2) (by omega)) h1 (d := 11) (by omega)
  have h2p := int_pow_lt_pow_left (mul_nonneg (by omega) (by omega)) h2 (d := 3) (by omega)
  have hmul1 : ((10 * A) ^ 2 * (A - 1)) ^ 11 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 11 * ((10 * A) * (A - 1)) ^ 3 :=
    mul_lt_mul_of_pos_right h1p (int_pow_pos (mul_pos (by omega) (by omega)) 3)
  have hmul2 : ((10 * A - 1) ^ 2 * A) ^ 11 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 11 * ((10 * A - 1) * A) ^ 3 :=
    mul_lt_mul_of_pos_left h2p (int_pow_pos (mul_pos (int_pow_pos (by omega) 2) (by omega)) 11)
  have hlt := lt_trans hmul1 hmul2
  rw [k26_ratio_pow_id1, k26_ratio_pow_id2] at hlt
  have hBle : (10 * A) ^ 25 * B ^ 14 ≤ (10 * A) ^ 25 * (A - 1) ^ 14 :=
    mul_le_mul_of_nonneg_left hBpow (int_pow_nonneg (by omega) 25)
  exact lt_of_le_of_lt hBle hlt

private lemma k26_pow_id1 (L v : ℤ) : (L * v ^ 12) ^ 13 = L ^ 13 * v ^ 156 := by ring
private lemma k26_pow_id2 (A B q v : ℤ) :
    ((10 * A - 1) * (1024 * v ^ 13)) ^ 12 * B ^ 12 = (10 * A - 1) ^ 12 * 1024 ^ 12 * B ^ 12 * v ^ 156 ∧
    (10 * A * q) ^ 12 * B ^ 12 = (10 * A) ^ 12 * (B * q) ^ 12 := ⟨by ring, by ring⟩
private lemma k26_pow_id3 (A u : ℤ) :
    (10 * A) ^ 12 * (A * (1024 * u ^ 13)) ^ 12 = (10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * u ^ 156 := by ring
private lemma k26_pow_id4 (A L u r : ℤ) :
    ((10 * A - 1) * (L * u ^ 12)) ^ 13 = (10 * A - 1) ^ 13 * L ^ 13 * u ^ 156 ∧
    (10 * A * r) ^ 13 = (10 * A) ^ 13 * r ^ 13 := ⟨by ring, by ring⟩
private lemma k26_chain_id1 (A B r : ℤ) :
    (10 * A - 1) ^ 25 * (1024 ^ 12 * (B ^ 2 * r) ^ 13) =
      ((10 * A - 1) ^ 25 * 1024 ^ 12 * B ^ 26) * r ^ 13 := by ring
private lemma k26_chain_id2 (A B L v : ℤ) :
    ((10 * A - 1) ^ 25 * 1024 ^ 12 * B ^ 26) * (L ^ 13 * v ^ 156) =
      ((10 * A - 1) ^ 13 * L ^ 13 * B ^ 14) * ((10 * A - 1) ^ 12 * 1024 ^ 12 * B ^ 12 * v ^ 156) := by ring
private lemma k26_chain_id3 (A B L u : ℤ) :
    ((10 * A - 1) ^ 13 * L ^ 13 * B ^ 14) * ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * u ^ 156) =
      ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * B ^ 14) * ((10 * A - 1) ^ 13 * L ^ 13 * u ^ 156) := by ring
private lemma k26_chain_id4 (A B r : ℤ) :
    ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * B ^ 14) * ((10 * A) ^ 13 * r ^ 13) =
      ((10 * A) ^ 25 * B ^ 14) * (A ^ 12 * 1024 ^ 12 * r ^ 13) := by ring
private lemma k26_chain_id5 (A r : ℤ) :
    ((10 * A - 1) ^ 25 * A ^ 14) * (A ^ 12 * 1024 ^ 12 * r ^ 13) =
      (10 * A - 1) ^ 25 * (1024 ^ 12 * (A ^ 2 * r) ^ 13) := by ring

private lemma k26_core {A B u v : ℤ}
    (hB : 1 ≤ B) (hBA : B < A) (hu : 7795401885802394663 * A ≤ u) (huv : u < v)
    (heq : B ^ 2 * P26 v = A ^ 2 * P26 u) : False := by
  have hA : 1 ≤ A := by omega
  have hu0 : 7795401885802394663 ≤ u := by
    have h1 : 7795401885802394663 * 1 ≤ 7795401885802394663 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have hvA : 7795401885802394663 * A ≤ v := by omega
  have hvB : 7795401885802394663 * B ≤ v := by
    have h1 : 7795401885802394663 * B ≤ 7795401885802394663 * A := mul_le_mul_of_nonneg_left (le_of_lt hBA) (by norm_num)
    omega
  have hv0 : 7795401885802394663 ≤ v := by omega
  have hQu_pos : 0 < Q26 u := Q26_pos (by linarith)
  have hQv_pos : 0 < Q26 v := Q26_pos (by linarith)
  have hRu_pos : 0 < R26 u := R26_pos (by omega)
  have hRv_pos : 0 < R26 v := R26_pos (by omega)
  obtain ⟨hAlo, hAhi⟩ := k26_sandwich hA hu
  obtain ⟨hBlo, hBhi⟩ := k26_sandwich hB hvB
  have hM2 : 1048576 * (B ^ 2 * P26 v) = 1048576 * (A ^ 2 * P26 u) :=
    congrArg (fun z => 1048576 * z) heq
  rw [hM2] at hBlo hBhi
  have hAQ1 : 1 ≤ A * Q26 u := by have := mul_pos (by omega : 0 < A) hQu_pos; omega
  have hBQ1 : 1 ≤ B * Q26 v := by have := mul_pos (by omega : 0 < B) hQv_pos; omega
  have hQeq : A * Q26 u = B * Q26 v :=
    runge_square_squeeze_eq hAQ1 hBQ1 hAlo hAhi hBlo hBhi
  have hReq : A ^ 2 * R26 u = B ^ 2 * R26 v := by
    have h1 := k26_scale_id A (P26 u) (Q26 u) (R26 u) (P26_add_R26_eq_Q26_sq u)
    have h2 := k26_scale_id B (P26 v) (Q26 v) (R26 v) (P26_add_R26_eq_Q26_sq v)
    have hsq : (A * Q26 u) ^ 2 = (B * Q26 v) ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hRv_pow : R26 v ^ 13 < 15964983062123304268800 ^ 13 * v ^ 156 := by
    have h0 := int_pow_lt_pow_left (le_of_lt hRv_pos) (R26_lt_lead (t := v) (by linarith)) (d := 13) (by omega)
    rw [k26_pow_id1] at h0; exact h0
  have hQv_pow : (10 * A - 1) ^ 12 * 1024 ^ 12 * B ^ 12 * v ^ 156 <
      (10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * u ^ 156 := by
    have h1 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 13)))
      (k26_Q_lower_scaled hA hvA) (d := 12) (by omega)
    have h2 : ((10 * A - 1) * (1024 * v ^ 13)) ^ 12 * B ^ 12 < (10 * A * Q26 v) ^ 12 * B ^ 12 :=
      mul_lt_mul_of_pos_right h1 (int_pow_pos (by omega) 12)
    obtain ⟨hp1, hp2⟩ := k26_pow_id2 A B (Q26 v) v
    rw [hp1, hp2, ← hQeq] at h2
    have h3 : A * Q26 u < A * (1024 * u ^ 13) := mul_lt_mul_of_pos_left (Q26_lt_lead (by omega)) (by omega)
    have h4 := int_pow_lt_pow_left (mul_nonneg (by omega) (le_of_lt hQu_pos)) h3 (d := 12) (by omega)
    have h5 : (10 * A) ^ 12 * (A * Q26 u) ^ 12 < (10 * A) ^ 12 * (A * (1024 * u ^ 13)) ^ 12 :=
      mul_lt_mul_of_pos_left h4 (int_pow_pos (by omega) 12)
    rw [k26_pow_id3] at h5
    exact lt_trans h2 h5
  have hRu_pow : (10 * A - 1) ^ 13 * 15964983062123304268800 ^ 13 * u ^ 156 < (10 * A) ^ 13 * R26 u ^ 13 := by
    have h0 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 12)))
      (k26_R_lower_scaled hA hu) (d := 13) (by omega)
    obtain ⟨hp1, hp2⟩ := k26_pow_id4 A 15964983062123304268800 u (R26 u)
    rw [hp1, hp2] at h0; exact h0
  have hAB := k26_ratio_gap hB hBA
  have hchain : (10 * A - 1) ^ 25 * (1024 ^ 12 * (B ^ 2 * R26 v) ^ 13) <
      (10 * A - 1) ^ 25 * (1024 ^ 12 * (A ^ 2 * R26 u) ^ 13) := by
    calc
      (10 * A - 1) ^ 25 * (1024 ^ 12 * (B ^ 2 * R26 v) ^ 13)
          = ((10 * A - 1) ^ 25 * 1024 ^ 12 * B ^ 26) * R26 v ^ 13 := k26_chain_id1 A B (R26 v)
      _ < ((10 * A - 1) ^ 25 * 1024 ^ 12 * B ^ 26) * (15964983062123304268800 ^ 13 * v ^ 156) :=
          mul_lt_mul_of_pos_left hRv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 25) (int_pow_pos (by norm_num) 12)) (int_pow_pos (by omega) 26))
      _ = ((10 * A - 1) ^ 13 * 15964983062123304268800 ^ 13 * B ^ 14) *
            ((10 * A - 1) ^ 12 * 1024 ^ 12 * B ^ 12 * v ^ 156) := k26_chain_id2 A B 15964983062123304268800 v
      _ < ((10 * A - 1) ^ 13 * 15964983062123304268800 ^ 13 * B ^ 14) *
            ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * u ^ 156) :=
          mul_lt_mul_of_pos_left hQv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 13) (int_pow_pos (by norm_num) 13)) (int_pow_pos (by omega) 14))
      _ = ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * B ^ 14) *
            ((10 * A - 1) ^ 13 * 15964983062123304268800 ^ 13 * u ^ 156) := k26_chain_id3 A B 15964983062123304268800 u
      _ < ((10 * A) ^ 12 * A ^ 12 * 1024 ^ 12 * B ^ 14) * ((10 * A) ^ 13 * R26 u ^ 13) :=
          mul_lt_mul_of_pos_left hRu_pow
            (mul_pos (mul_pos (mul_pos (int_pow_pos (by omega) 12) (int_pow_pos (by omega) 12))
              (by norm_num)) (int_pow_pos (by omega) 14))
      _ = ((10 * A) ^ 25 * B ^ 14) * (A ^ 12 * 1024 ^ 12 * R26 u ^ 13) := k26_chain_id4 A B (R26 u)
      _ < ((10 * A - 1) ^ 25 * A ^ 14) * (A ^ 12 * 1024 ^ 12 * R26 u ^ 13) :=
          mul_lt_mul_of_pos_right hAB
            (mul_pos (mul_pos (int_pow_pos (by omega) 12) (int_pow_pos (by norm_num) 12)) (int_pow_pos hRu_pos 13))
      _ = (10 * A - 1) ^ 25 * (1024 ^ 12 * (A ^ 2 * R26 u) ^ 13) := k26_chain_id5 A (R26 u)
  rw [hReq] at hchain
  exact lt_irrefl _ hchain

/-- Unconditional Runge height bound for `k = 26` covering all square ratios (`1 ≤ B < A`):
if `B ^ 2 * ∏ Ioc m (m+26) = A ^ 2 * ∏ Ioc n (n+26)` with `n < m`,
then `2 * n + 27 < 7795401885802394663 * A`. -/
private theorem k26_square_ratio_runge_bound {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 26), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 26), i) :
    2 * n + 27 < 7795401885802394663 * A := by
  by_contra hge
  have hcast : ((B : ℤ) ^ 2) * ((∏ i ∈ Ioc m (m + 26), i : ℕ) : ℤ) =
      ((A : ℤ) ^ 2) * ((∏ i ∈ Ioc n (n + 26), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 26, nat_cast_prod_Ioc n 26] at hcast
  have hm_eq := prod_Ioc_even_centered 13 m
  have hn_eq := prod_Ioc_even_centered 13 n
  rw [show (2 * 13 : ℕ) = 26 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 26 * ∏ i ∈ Ioc m (m + 26), (i : ℤ) = P26 (2 * (m : ℤ) + 27) := by
    rw [hm_eq, ← prod_range_13_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 26 * ∏ i ∈ Ioc n (n + 26), (i : ℤ) = P26 (2 * (n : ℤ) + 27) := by
    rw [hn_eq, ← prod_range_13_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : (B : ℤ) ^ 2 * P26 (2 * (m : ℤ) + 27) =
      (A : ℤ) ^ 2 * P26 (2 * (n : ℤ) + 27) := by
    rw [← hPm, ← hPn]
    calc
      (B : ℤ) ^ 2 * ((2 : ℤ) ^ 26 * ∏ i ∈ Ioc m (m + 26), (i : ℤ))
          = (2 : ℤ) ^ 26 * ((B : ℤ) ^ 2 * ∏ i ∈ Ioc m (m + 26), (i : ℤ)) := by ring
      _ = (2 : ℤ) ^ 26 * ((A : ℤ) ^ 2 * ∏ i ∈ Ioc n (n + 26), (i : ℤ)) := by rw [hcast]
      _ = (A : ℤ) ^ 2 * ((2 : ℤ) ^ 26 * ∏ i ∈ Ioc n (n + 26), (i : ℤ)) := by ring
  have hu : (7795401885802394663 : ℤ) * (A : ℤ) ≤ 2 * (n : ℤ) + 27 := by
    have : 7795401885802394663 * A ≤ 2 * n + 27 := by omega
    exact_mod_cast this
  exact k26_core (by omega) (by omega) hu (by omega) hPeq

/-- Uniform specialization of `k26_square_ratio_runge_bound` to all 13 surviving
square ratios for `k = 26` (`max A = 30`): `2 * n + 27 < 233862056574071839890`. -/
private theorem k26_thirteen_square_ratios_runge_bound {a b n m : ℕ}
    (hrat : isThirteenSquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 26), i = a * ∏ i ∈ Finset.Ioc n (n + 26), i) :
    2 * n + 27 < 233862056574071839890 := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := k26_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 5) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 5) (B := 2) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 5) (B := 3) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 6) (B := 5) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 10) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 10) (B := 3) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 15) (B := 1) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 15) (B := 2) (by omega) (by omega) hnm heq; omega
  · have h := k26_square_ratio_runge_bound (A := 30) (B := 1) (by omega) (by omega) hnm heq; omega

-- =============================================================================
-- SECTION 5: k = 28, ALL 13 SQUARE RATIOS -- UNCONDITIONAL BOUND 2 * n + 29 < 17789924106
-- =============================================================================

/-- Centered `k = 28` polynomial `P28 S = ∏_{j=0}^{13} (S - (2j+1)^2)` (`S = (2 * n + 29) ^ 2`). -/
private def P28 (S : ℤ) : ℤ :=
  (S - 1) * (S - 9) * (S - 25) * (S - 49) * (S - 81) * (S - 121) * (S - 169) * (S - 225) * (S - 289) * (S - 361) * (S - 441) * (S - 529) * (S - 625) * (S - 729)

/-- Monic degree-7 Runge square polynomial for `k = 28` (`M28 = 1`). -/
private def Q28 (S : ℤ) : ℤ :=
  S ^ 7 - 1827 * S ^ 6 + 1240533 * S ^ 5 - 392855199 * S ^ 4 + 59494839075 * S ^ 3 - 3998126300553 * S ^ 2 + 68922176202951 * S - 15390097202483829

/-- Degree-6 Runge square remainder `R28 S = Q28 S ^ 2 - P28 S`. -/
private def R28 (S : ℤ) : ℤ :=
  21098759979340624896 * S ^ 6 - 23842979238602673723392 * S ^ 5 + 9532983871938306010033152 * S ^ 4 - 1628940093510881216919490560 * S ^ 3 + 117251030005615363837162982400 * S ^ 2 - 2066038537427621024959391275008 * S + 236809527564209472536296346735616

private def Q28_tail (S : ℤ) : ℤ :=
  1240533 * S ^ 5 - 392855199 * S ^ 4 + 59494839075 * S ^ 3 - 3998126300553 * S ^ 2 + 68922176202951 * S - 15390097202483829

private def R28_tail (S : ℤ) : ℤ :=
  9532983871938306010033152 * S ^ 4 - 1628940093510881216919490560 * S ^ 3 + 117251030005615363837162982400 * S ^ 2 - 2066038537427621024959391275008 * S + 236809527564209472536296346735616

private def p28_c1 (S : ℤ) : ℤ :=
  (S - 1) * (S - 9) * (S - 25) * (S - 49) * (S - 81)

private def p28_c2 (S : ℤ) : ℤ :=
  (S - 121) * (S - 169) * (S - 225) * (S - 289) * (S - 361)

private def p28_c3 (S : ℤ) : ℤ :=
  (S - 441) * (S - 529) * (S - 625) * (S - 729)

private lemma p28_c1_eq (S : ℤ) :
    p28_c1 S = S ^ 5 - 165 * S ^ 4 + 8778 * S ^ 3 - 172810 * S ^ 2 + 1057221 * S - 893025 := by
  unfold p28_c1; ring

private lemma p28_c2_eq (S : ℤ) :
    p28_c2 S = S ^ 5 - 1165 * S ^ 4 + 524778 * S ^ 3 - 114034810 * S ^ 2 + 11931557221 * S - 480020337225 := by
  unfold p28_c2; ring

private lemma p28_c3_eq (S : ℤ) :
    p28_c3 S = S ^ 4 - 2324 * S ^ 3 + 2002294 * S ^ 2 - 757829556 * S + 106292300625 := by
  unfold p28_c3; ring

private lemma prod_range_14_eq (S : ℤ) :
    ∏ j ∈ range 14, (S - (2 * (j : ℤ) + 1) ^ 2) = P28 S := by
  unfold P28
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-- Exact Runge square identity for `k = 28`: `P28 S + R28 S = Q28 S ^ 2`. -/
private lemma P28_add_R28_eq_Q28_sq (S : ℤ) : P28 S + R28 S = Q28 S ^ 2 := by
  have hP : P28 S = p28_c1 S * p28_c2 S * p28_c3 S := by
    unfold P28 p28_c1 p28_c2 p28_c3; ac_rfl
  rw [hP, p28_c1_eq, p28_c2_eq, p28_c3_eq]
  unfold Q28 R28; ring

private lemma Q28_pos_shift (s : ℤ) :
    Q28 (s + 700) =
      (((((((1) * s + 3073) * s + 3857133) * s + 2525560301) * s + 908391981875) * s + 170504440696947) * s + 13351152267678751) * s + 61928371693611871 := by
  unfold Q28; ring

private lemma Q28_pos {x : ℤ} (hx : 700 ≤ x) : 0 < Q28 x := by
  have hs : 0 ≤ x - 700 := by omega
  have heq : x = (x - 700) + 700 := by omega
  rw [heq, Q28_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R28_pos_shift (s : ℤ) :
    R28 (s + 700) =
      ((((((21098759979340624896) * s + 64771812674627950839808) * s + 81158442384982540963761152) * s + 52970309937039961153112535040) * s + 18929214694319474169513139686400) * s + 3499712300732957497933126204884992) * s + 261345055009765224339859676950230016 := by
  unfold R28; ring

private lemma R28_pos {x : ℤ} (hx : 700 ≤ x) : 0 < R28 x := by
  have hs : 0 ≤ x - 700 := by omega
  have heq : x = (x - 700) + 700 := by omega
  rw [heq, R28_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma Q28_lt_lead_shift (s : ℤ) :
    (s + 700) ^ 7 - Q28 (s + 700) =
      ((((((1827) * s + 6432867) * s + 9479439699) * s + 7495108018125) * s + 3358965559303053) * s + 810191847732321249) * s + 82292371628306388129 := by
  unfold Q28; ring

private lemma Q28_lt_lead {x : ℤ} (hx : 700 ≤ x) : Q28 x < x ^ 7 := by
  have hs : 0 ≤ x - 700 := by omega
  have hpos : 0 < x ^ 7 - Q28 x := by
    have heq : x = (x - 700) + 700 := by omega
    rw [heq, Q28_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R28_lt_lead_shift (s : ℤ) :
    21098759979340624896 * (s + 700) ^ 6 - R28 (s + 700) =
      (((((23842979238602673723392) * s + 73917443463171052021838848) * s + 91767183521236725633447464960) * s + 57057969371275786393430860313600) * s + 17776699237633715459691193795115008) * s + 2220902957799679954049644323049769984 := by
  unfold R28; ring

private lemma R28_lt_lead {x : ℤ} (hx : 700 ≤ x) : R28 x < 21098759979340624896 * x ^ 6 := by
  have hs : 0 ≤ x - 700 := by omega
  have hpos : 0 < 21098759979340624896 * x ^ 6 - R28 x := by
    have heq : x = (x - 700) + 700 := by omega
    rw [heq, R28_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q28_tail_pos_shift (s : ℤ) :
    Q28_tail (s + 700) =
      (((((1240533) * s + 3949010301) * s + 5038111981875) * s + 3220974940696947) * s + 1032191492267678751) * s + 132652351371693611871 := by
  unfold Q28_tail; ring

private lemma Q28_tail_pos {x : ℤ} (hx : 700 ≤ x) : 0 < Q28_tail x := by
  have hs : 0 ≤ x - 700 := by omega
  have heq : x = (x - 700) + 700 := by omega
  rw [heq, Q28_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma R28_tail_pos_shift (s : ℤ) :
    R28_tail (s + 700) =
      ((((9532983871938306010033152) * s + 25063414747916375611173335040) * s + 24723449417131384477803699686400) * s + 10846797338308794345240902204884992) * s + 1786386562832271418640849116950230016 := by
  unfold R28_tail; ring

private lemma R28_tail_pos {x : ℤ} (hx : 700 ≤ x) : 0 < R28_tail x := by
  have hs : 0 ≤ x - 700 := by omega
  have heq : x = (x - 700) + 700 := by omega
  rw [heq, R28_tail_pos_shift]
  exact horner_pos (horner_pos (horner_pos (horner_pos ((by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)

private lemma k28_scale_id (C p q r : ℤ) (h : p + r = q ^ 2) :
    C ^ 2 * p + C ^ 2 * r = (C * q) ^ 2 := by
  have h1 : C ^ 2 * (p + r) = (C * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k28_Q_scaled_id (A x : ℤ) :
    10 * A * Q28 x - (10 * A - 1) * x ^ 7 =
      x ^ 7 - 18270 * A * x ^ 6 + 10 * A * Q28_tail x := by
  unfold Q28 Q28_tail; ring

private lemma k28_R_scaled_id (A x : ℤ) :
    10 * A * R28 x - (10 * A - 1) * (21098759979340624896 * x ^ 6) =
      21098759979340624896 * x ^ 6 - 238429792386026737233920 * A * x ^ 5 + 10 * A * R28_tail x := by
  unfold R28 R28_tail; ring

private lemma k28_Q_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 10549379989670314276 * A ≤ x) :
    (10 * A - 1) * x ^ 7 < 10 * A * Q28 x := by
  have hx0 : 10549379989670314276 ≤ x := by
    have h1 : 10549379989670314276 * 1 ≤ 10549379989670314276 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < Q28_tail x := Q28_tail_pos (by omega)
  have hdom : 18270 * A < x := by omega
  have hdomP : 18270 * A * x ^ 6 < x ^ 7 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 6)
    have h2 : x * x ^ 6 = x ^ 7 := by ring
    have h3 : (18270 * A) * x ^ 6 = 18270 * A * x ^ 6 := by ring
    omega
  have hAtail : 0 < 10 * A * Q28_tail x := mul_pos (by omega) htail
  have hid := k28_Q_scaled_id A x
  omega

private lemma k28_R_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 10549379989670314276 * A ≤ x) :
    (10 * A - 1) * (21098759979340624896 * x ^ 6) < 10 * A * R28 x := by
  have hx0 : 10549379989670314276 ≤ x := by
    have h1 : 10549379989670314276 * 1 ≤ 10549379989670314276 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 0 < R28_tail x := R28_tail_pos (by omega)
  have hdom : 238429792386026737233920 * A < 21098759979340624896 * x := by omega
  have hdomP : 238429792386026737233920 * A * x ^ 5 < 21098759979340624896 * x ^ 6 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 5)
    have h2 : (21098759979340624896 * x) * x ^ 5 = 21098759979340624896 * x ^ 6 := by ring
    have h3 : (238429792386026737233920 * A) * x ^ 5 = 238429792386026737233920 * A * x ^ 5 := by ring
    omega
  have hAtail : 0 < 10 * A * R28_tail x := mul_pos (by omega) htail
  have hid := k28_R_scaled_id A x
  omega

private lemma k28_sand_id (C x : ℤ) :
    2 * (C * Q28 x) - 1 =
      2 * C * x ^ 7 - 3654 * C * x ^ 6 + 2 * C * Q28_tail x - 1 := by
  unfold Q28 Q28_tail; ring

private lemma k28_sandwich {C x : ℤ} (hC : 1 ≤ C) (hx : 10549379989670314276 * C ≤ x) :
    (C * Q28 x - 1) ^ 2 < C ^ 2 * P28 x ∧ C ^ 2 * P28 x < (C * Q28 x) ^ 2 := by
  have hx0 : 10549379989670314276 ≤ x := by
    have h1 : 10549379989670314276 * 1 ≤ 10549379989670314276 * C := mul_le_mul_of_nonneg_left hC (by norm_num)
    omega
  have hQ : 1 ≤ Q28 x := by have := Q28_pos (by linarith); omega
  have hR : 0 < R28 x := R28_pos (by omega)
  have hid := k28_scale_id C (P28 x) (Q28 x) (R28 x) (P28_add_R28_eq_Q28_sq x)
  have hC2R_pos : 0 < C ^ 2 * R28 x := mul_pos (int_pow_pos (by omega) 2) hR
  have hRlt : C ^ 2 * R28 x < 21098759979340624896 * C ^ 2 * x ^ 6 := by
    have h1 := mul_lt_mul_of_pos_left (R28_lt_lead (x := x) (by linarith)) (int_pow_pos (by omega : 0 < C) 2)
    have h2 : C ^ 2 * (21098759979340624896 * x ^ 6) = 21098759979340624896 * C ^ 2 * x ^ 6 := by ring
    omega
  have hstep1 : 21098759979340628552 * C ^ 2 * x ^ 6 ≤ 2 * C * x ^ 7 := by
    have h1 : (2 * C * x ^ 6) * (10549379989670314276 * C) ≤ (2 * C * x ^ 6) * x :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by omega) (int_pow_nonneg (by omega) 6))
    have h2 : (2 * C * x ^ 6) * (10549379989670314276 * C) = 21098759979340628552 * C ^ 2 * x ^ 6 := by ring
    have h3 : (2 * C * x ^ 6) * x = 2 * C * x ^ 7 := by ring
    omega
  have hgapC : 3654 * C * x ^ 6 + 1 < 3656 * C ^ 2 * x ^ 6 := by
    have hCx : 1 ≤ C * x ^ 6 := by
      have := mul_pos (by omega : 0 < C) (int_pow_pos (by omega : 0 < x) 6); omega
    have hC2 : C ≤ C ^ 2 := by
      have h1 : 1 * C ≤ C * C := mul_le_mul_of_nonneg_right hC (by omega)
      rw [← sq] at h1; omega
    have hCx2 : C * x ^ 6 ≤ C ^ 2 * x ^ 6 :=
      mul_le_mul_of_nonneg_right hC2 (int_pow_nonneg (by omega) 6)
    have hr1 : 3654 * C * x ^ 6 = 3654 * (C * x ^ 6) := by ring
    have hr2 : 3656 * C ^ 2 * x ^ 6 = 3656 * (C ^ 2 * x ^ 6) := by ring
    omega
  have htail : 0 < 2 * C * Q28_tail x := mul_pos (by omega) (Q28_tail_pos (by omega))
  have hsand := k28_sand_id C x
  have hsq := sq_sub_one_id (C * Q28 x)
  exact ⟨by linarith, by linarith⟩

private lemma k28_ratio_pow_id1 (A : ℤ) :
    ((10 * A) ^ 2 * (A - 1)) ^ 5 * ((10 * A) * (A - 1)) ^ 3 =
      (10 * A) ^ 13 * (A - 1) ^ 8 := by ring

private lemma k28_ratio_pow_id2 (A : ℤ) :
    ((10 * A - 1) ^ 2 * A) ^ 5 * ((10 * A - 1) * A) ^ 3 =
      (10 * A - 1) ^ 13 * A ^ 8 := by ring

private lemma k28_ratio_gap {A B : ℤ} (hB : 1 ≤ B) (hBA : B < A) :
    (10 * A) ^ 13 * B ^ 8 < (10 * A - 1) ^ 13 * A ^ 8 := by
  have hA2 : 2 ≤ A := by omega
  have hBpow : B ^ 8 ≤ (A - 1) ^ 8 := int_pow_le_pow_left (by omega) (by omega) 8
  have h1 : (10 * A) ^ 2 * (A - 1) < (10 * A - 1) ^ 2 * A := by
    have := ratio_g1 A; nlinarith
  have h2 : (10 * A) * (A - 1) < (10 * A - 1) * A := by
    have := ratio_g2 A; omega
  have h1p := int_pow_lt_pow_left (mul_nonneg (int_pow_nonneg (by omega) 2) (by omega)) h1 (d := 5) (by omega)
  have h2p := int_pow_lt_pow_left (mul_nonneg (by omega) (by omega)) h2 (d := 3) (by omega)
  have hmul1 : ((10 * A) ^ 2 * (A - 1)) ^ 5 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 5 * ((10 * A) * (A - 1)) ^ 3 :=
    mul_lt_mul_of_pos_right h1p (int_pow_pos (mul_pos (by omega) (by omega)) 3)
  have hmul2 : ((10 * A - 1) ^ 2 * A) ^ 5 * ((10 * A) * (A - 1)) ^ 3 <
      ((10 * A - 1) ^ 2 * A) ^ 5 * ((10 * A - 1) * A) ^ 3 :=
    mul_lt_mul_of_pos_left h2p (int_pow_pos (mul_pos (int_pow_pos (by omega) 2) (by omega)) 5)
  have hlt := lt_trans hmul1 hmul2
  rw [k28_ratio_pow_id1, k28_ratio_pow_id2] at hlt
  have hBle : (10 * A) ^ 13 * B ^ 8 ≤ (10 * A) ^ 13 * (A - 1) ^ 8 :=
    mul_le_mul_of_nonneg_left hBpow (int_pow_nonneg (by omega) 13)
  exact lt_of_le_of_lt hBle hlt

private lemma k28_pow_id1 (L v : ℤ) : (L * v ^ 6) ^ 7 = L ^ 7 * v ^ 42 := by ring
private lemma k28_pow_id2 (A B q v : ℤ) :
    ((10 * A - 1) * v ^ 7) ^ 6 * B ^ 6 = (10 * A - 1) ^ 6 * B ^ 6 * v ^ 42 ∧
    (10 * A * q) ^ 6 * B ^ 6 = (10 * A) ^ 6 * (B * q) ^ 6 := ⟨by ring, by ring⟩
private lemma k28_pow_id3 (A u : ℤ) :
    (10 * A) ^ 6 * (A * u ^ 7) ^ 6 = (10 * A) ^ 6 * A ^ 6 * u ^ 42 := by ring
private lemma k28_pow_id4 (A L u r : ℤ) :
    ((10 * A - 1) * (L * u ^ 6)) ^ 7 = (10 * A - 1) ^ 7 * L ^ 7 * u ^ 42 ∧
    (10 * A * r) ^ 7 = (10 * A) ^ 7 * r ^ 7 := ⟨by ring, by ring⟩
private lemma k28_chain_id1 (A B r : ℤ) :
    (10 * A - 1) ^ 13 * (B ^ 2 * r) ^ 7 =
      ((10 * A - 1) ^ 13 * B ^ 14) * r ^ 7 := by ring
private lemma k28_chain_id2 (A B L v : ℤ) :
    ((10 * A - 1) ^ 13 * B ^ 14) * (L ^ 7 * v ^ 42) =
      ((10 * A - 1) ^ 7 * L ^ 7 * B ^ 8) * ((10 * A - 1) ^ 6 * B ^ 6 * v ^ 42) := by ring
private lemma k28_chain_id3 (A B L u : ℤ) :
    ((10 * A - 1) ^ 7 * L ^ 7 * B ^ 8) * ((10 * A) ^ 6 * A ^ 6 * u ^ 42) =
      ((10 * A) ^ 6 * A ^ 6 * B ^ 8) * ((10 * A - 1) ^ 7 * L ^ 7 * u ^ 42) := by ring
private lemma k28_chain_id4 (A B r : ℤ) :
    ((10 * A) ^ 6 * A ^ 6 * B ^ 8) * ((10 * A) ^ 7 * r ^ 7) =
      ((10 * A) ^ 13 * B ^ 8) * (A ^ 6 * r ^ 7) := by ring
private lemma k28_chain_id5 (A r : ℤ) :
    ((10 * A - 1) ^ 13 * A ^ 8) * (A ^ 6 * r ^ 7) =
      (10 * A - 1) ^ 13 * (A ^ 2 * r) ^ 7 := by ring

private lemma k28_core {A B u v : ℤ}
    (hB : 1 ≤ B) (hBA : B < A) (hu : 10549379989670314276 * A ≤ u) (huv : u < v)
    (heq : B ^ 2 * P28 v = A ^ 2 * P28 u) : False := by
  have hA : 1 ≤ A := by omega
  have hu0 : 10549379989670314276 ≤ u := by
    have h1 : 10549379989670314276 * 1 ≤ 10549379989670314276 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have hvA : 10549379989670314276 * A ≤ v := by omega
  have hvB : 10549379989670314276 * B ≤ v := by
    have h1 : 10549379989670314276 * B ≤ 10549379989670314276 * A := mul_le_mul_of_nonneg_left (le_of_lt hBA) (by norm_num)
    omega
  have hv0 : 10549379989670314276 ≤ v := by omega
  have hQu_pos : 0 < Q28 u := Q28_pos (by linarith)
  have hQv_pos : 0 < Q28 v := Q28_pos (by linarith)
  have hRu_pos : 0 < R28 u := R28_pos (by omega)
  have hRv_pos : 0 < R28 v := R28_pos (by omega)
  obtain ⟨hAlo, hAhi⟩ := k28_sandwich hA hu
  obtain ⟨hBlo, hBhi⟩ := k28_sandwich hB hvB
  rw [heq] at hBlo hBhi
  have hAQ1 : 1 ≤ A * Q28 u := by have := mul_pos (by omega : 0 < A) hQu_pos; omega
  have hBQ1 : 1 ≤ B * Q28 v := by have := mul_pos (by omega : 0 < B) hQv_pos; omega
  have hQeq : A * Q28 u = B * Q28 v :=
    runge_square_squeeze_eq hAQ1 hBQ1 hAlo hAhi hBlo hBhi
  have hReq : A ^ 2 * R28 u = B ^ 2 * R28 v := by
    have h1 := k28_scale_id A (P28 u) (Q28 u) (R28 u) (P28_add_R28_eq_Q28_sq u)
    have h2 := k28_scale_id B (P28 v) (Q28 v) (R28 v) (P28_add_R28_eq_Q28_sq v)
    have hsq : (A * Q28 u) ^ 2 = (B * Q28 v) ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hRv_pow : R28 v ^ 7 < 21098759979340624896 ^ 7 * v ^ 42 := by
    have h0 := int_pow_lt_pow_left (le_of_lt hRv_pos) (R28_lt_lead (x := v) (by linarith)) (d := 7) (by omega)
    rw [k28_pow_id1] at h0; exact h0
  have hQv_pow : (10 * A - 1) ^ 6 * B ^ 6 * v ^ 42 <
      (10 * A) ^ 6 * A ^ 6 * u ^ 42 := by
    have h1 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (int_pow_nonneg (by omega) 7))
      (k28_Q_lower_scaled hA hvA) (d := 6) (by omega)
    have h2 : ((10 * A - 1) * v ^ 7) ^ 6 * B ^ 6 < (10 * A * Q28 v) ^ 6 * B ^ 6 :=
      mul_lt_mul_of_pos_right h1 (int_pow_pos (by omega) 6)
    obtain ⟨hp1, hp2⟩ := k28_pow_id2 A B (Q28 v) v
    rw [hp1, hp2, ← hQeq] at h2
    have h3 : A * Q28 u < A * u ^ 7 := mul_lt_mul_of_pos_left (Q28_lt_lead (by omega)) (by omega)
    have h4 := int_pow_lt_pow_left (mul_nonneg (by omega) (le_of_lt hQu_pos)) h3 (d := 6) (by omega)
    have h5 : (10 * A) ^ 6 * (A * Q28 u) ^ 6 < (10 * A) ^ 6 * (A * u ^ 7) ^ 6 :=
      mul_lt_mul_of_pos_left h4 (int_pow_pos (by omega) 6)
    rw [k28_pow_id3] at h5
    exact lt_trans h2 h5
  have hRu_pow : (10 * A - 1) ^ 7 * 21098759979340624896 ^ 7 * u ^ 42 < (10 * A) ^ 7 * R28 u ^ 7 := by
    have h0 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 6)))
      (k28_R_lower_scaled hA hu) (d := 7) (by omega)
    obtain ⟨hp1, hp2⟩ := k28_pow_id4 A 21098759979340624896 u (R28 u)
    rw [hp1, hp2] at h0; exact h0
  have hAB := k28_ratio_gap hB hBA
  have hchain : (10 * A - 1) ^ 13 * (B ^ 2 * R28 v) ^ 7 <
      (10 * A - 1) ^ 13 * (A ^ 2 * R28 u) ^ 7 := by
    calc
      (10 * A - 1) ^ 13 * (B ^ 2 * R28 v) ^ 7
          = ((10 * A - 1) ^ 13 * B ^ 14) * R28 v ^ 7 := k28_chain_id1 A B (R28 v)
      _ < ((10 * A - 1) ^ 13 * B ^ 14) * (21098759979340624896 ^ 7 * v ^ 42) :=
          mul_lt_mul_of_pos_left hRv_pow
            (mul_pos (int_pow_pos (by omega) 13) (int_pow_pos (by omega) 14))
      _ = ((10 * A - 1) ^ 7 * 21098759979340624896 ^ 7 * B ^ 8) *
            ((10 * A - 1) ^ 6 * B ^ 6 * v ^ 42) := k28_chain_id2 A B 21098759979340624896 v
      _ < ((10 * A - 1) ^ 7 * 21098759979340624896 ^ 7 * B ^ 8) *
            ((10 * A) ^ 6 * A ^ 6 * u ^ 42) :=
          mul_lt_mul_of_pos_left hQv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 7) (int_pow_pos (by norm_num) 7)) (int_pow_pos (by omega) 8))
      _ = ((10 * A) ^ 6 * A ^ 6 * B ^ 8) *
            ((10 * A - 1) ^ 7 * 21098759979340624896 ^ 7 * u ^ 42) := k28_chain_id3 A B 21098759979340624896 u
      _ < ((10 * A) ^ 6 * A ^ 6 * B ^ 8) * ((10 * A) ^ 7 * R28 u ^ 7) :=
          mul_lt_mul_of_pos_left hRu_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 6) (int_pow_pos (by omega) 6))
              (int_pow_pos (by omega) 8))
      _ = ((10 * A) ^ 13 * B ^ 8) * (A ^ 6 * R28 u ^ 7) := k28_chain_id4 A B (R28 u)
      _ < ((10 * A - 1) ^ 13 * A ^ 8) * (A ^ 6 * R28 u ^ 7) :=
          mul_lt_mul_of_pos_right hAB
            (mul_pos (int_pow_pos (by omega) 6) (int_pow_pos hRu_pos 7))
      _ = (10 * A - 1) ^ 13 * (A ^ 2 * R28 u) ^ 7 := k28_chain_id5 A (R28 u)
  rw [hReq] at hchain
  exact lt_irrefl _ hchain

/-- Parametric unconditional Runge height bound for `k = 28` (`1 ≤ B < A`):
if `B ^ 2 * ∏ Ioc m (m+28) = A ^ 2 * ∏ Ioc n (n+28)` with `n < m`,
then `(2 * n + 29) ^ 2 < 10549379989670314276 * A`. -/
private theorem k28_square_ratio_runge_bound_sq {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 28), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 28), i) :
    (2 * n + 29) ^ 2 < 10549379989670314276 * A := by
  by_contra hge
  have hcast : ((B : ℤ) ^ 2) * ((∏ i ∈ Ioc m (m + 28), i : ℕ) : ℤ) =
      ((A : ℤ) ^ 2) * ((∏ i ∈ Ioc n (n + 28), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 28, nat_cast_prod_Ioc n 28] at hcast
  have hm_eq := prod_Ioc_even_centered 14 m
  have hn_eq := prod_Ioc_even_centered 14 n
  rw [show (2 * 14 : ℕ) = 28 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 28 * ∏ i ∈ Ioc m (m + 28), (i : ℤ) = P28 ((2 * (m : ℤ) + 29) ^ 2) := by
    rw [hm_eq, ← prod_range_14_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 28 * ∏ i ∈ Ioc n (n + 28), (i : ℤ) = P28 ((2 * (n : ℤ) + 29) ^ 2) := by
    rw [hn_eq, ← prod_range_14_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : (B : ℤ) ^ 2 * P28 ((2 * (m : ℤ) + 29) ^ 2) =
      (A : ℤ) ^ 2 * P28 ((2 * (n : ℤ) + 29) ^ 2) := by
    rw [← hPm, ← hPn]
    calc
      (B : ℤ) ^ 2 * ((2 : ℤ) ^ 28 * ∏ i ∈ Ioc m (m + 28), (i : ℤ))
          = (2 : ℤ) ^ 28 * ((B : ℤ) ^ 2 * ∏ i ∈ Ioc m (m + 28), (i : ℤ)) := by ring
      _ = (2 : ℤ) ^ 28 * ((A : ℤ) ^ 2 * ∏ i ∈ Ioc n (n + 28), (i : ℤ)) := by rw [hcast]
      _ = (A : ℤ) ^ 2 * ((2 : ℤ) ^ 28 * ∏ i ∈ Ioc n (n + 28), (i : ℤ)) := by ring
  have hu : (10549379989670314276 : ℤ) * (A : ℤ) ≤ (2 * (n : ℤ) + 29) ^ 2 := by
    have : 10549379989670314276 * A ≤ (2 * n + 29) ^ 2 := by omega
    exact_mod_cast this
  have huv : (2 * (n : ℤ) + 29) ^ 2 < (2 * (m : ℤ) + 29) ^ 2 :=
    int_pow_lt_pow_left (by omega) (by omega) (by omega)
  exact k28_core (by omega) (by omega) hu huv hPeq

/-- Unconditional Runge height bound for `k = 28` (`1 ≤ B < A ≤ 30`):
if `B ^ 2 * ∏ Ioc m (m+28) = A ^ 2 * ∏ Ioc n (n+28)` with `n < m`,
then `2 * n + 29 < 17789924106`. -/
private theorem k28_square_ratio_runge_bound {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hA30 : A ≤ 30) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 28), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 28), i) :
    2 * n + 29 < 17789924106 := by
  have hsq := k28_square_ratio_runge_bound_sq hB hBA hnm heq
  by_contra hge
  have hle : 17789924106 ≤ 2 * n + 29 := by omega
  have hpow : 17789924106 ^ 2 ≤ (2 * n + 29) ^ 2 := Nat.pow_le_pow_left hle 2
  have hbound : 10549379989670314276 * A ≤ 10549379989670314276 * 30 := Nat.mul_le_mul_left 10549379989670314276 hA30
  have hcmp : 10549379989670314276 * 30 ≤ 17789924106 ^ 2 := by norm_num
  omega

/-- Specialization of `k28_square_ratio_runge_bound` to all 13 surviving
square ratios for `k = 28`: `2 * n + 29 < 17789924106`. -/
private theorem k28_thirteen_square_ratios_runge_bound {a b n m : ℕ}
    (hrat : isThirteenSquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 28), i = a * ∏ i ∈ Finset.Ioc n (n + 28), i) :
    2 * n + 29 < 17789924106 := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact k28_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 5) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 5) (B := 2) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 5) (B := 3) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 6) (B := 5) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 10) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 10) (B := 3) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 15) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 15) (B := 2) (by omega) (by omega) (by omega) hnm heq
  · exact k28_square_ratio_runge_bound (A := 30) (B := 1) (by omega) (by omega) (by omega) hnm heq

end Erdos677RungeK22K24K26K28Squares

def H1 : Prop :=
  ∀ m n : ℕ, 25000 ≤ m → 2245 ≤ n → n + 26 ≤ m → m + 1 < 11 * (n + 25) →
    Finset.lcmInterval m 25 ≠ Finset.lcmInterval n 25

def H2 : Prop :=
  ∀ m n : ℕ, 25000 ≤ m → 2245 ≤ n → n + 27 ≤ m → m + 1 < 11 * (n + 26) →
    (∀ A B : ℕ, 1 ≤ B → B < A →
      B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 26), i = A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 26), i →
      2 * n + 27 < 7795401885802394663 * A) →
    Finset.lcmInterval m 26 ≠ Finset.lcmInterval n 26

def H3 : Prop :=
  ∀ m n : ℕ, 25000 ≤ m → 2245 ≤ n → n + 28 ≤ m → m + 1 < 11 * (n + 27) →
    (338726921 ≤ n → 8 * ∏ i ∈ Finset.Ioc n (n + 27), i ≠ ∏ i ∈ Finset.Ioc m (m + 27), i) →
    Finset.lcmInterval m 27 ≠ Finset.lcmInterval n 27

def H4 : Prop :=
  ∀ m n : ℕ, 25000 ≤ m → 2245 ≤ n → n + 29 ≤ m → m + 1 < 11 * (n + 28) →
    (∀ A B : ℕ, 1 ≤ B → B < A → A ≤ 30 →
      B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 28), i = A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 28), i →
      2 * n + 29 < 17789924106) →
    Finset.lcmInterval m 28 ≠ Finset.lcmInterval n 28

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 k m n hk25 hk28 hm hn hmn hrat
  have hcases : k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h1 m n hm hn hmn hrat
  · exact h2 m n hm hn hmn hrat
      (fun A B hB hBA heq => Erdos677RungeK22K24K26K28Squares.k26_square_ratio_runge_bound hB hBA (by omega) heq)
  · exact h3 m n hm hn hmn hrat
      (fun hn3 => Erdos677RungeK21K27Unconditional.k27_ratio_8_1_no_collision_ge hn3 (by omega))
  · exact h4 m n hm hn hmn hrat
      (fun A B hB hBA hA30 heq => Erdos677RungeK22K24K26K28Squares.k28_square_ratio_runge_bound hB hBA hA30 (by omega) heq)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
