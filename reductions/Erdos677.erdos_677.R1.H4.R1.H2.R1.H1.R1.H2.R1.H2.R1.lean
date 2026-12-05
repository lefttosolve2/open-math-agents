/-
Erdős Problem #677 — k = 9, 10, 11 Unconditional Runge Power-Ratio Exclusions
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Unconditional Runge Closures for k = 9 and k = 10, and k = 8 Quartic Reduction

Completely elementary, self-contained, pure-`ℕ` formalization in Lean 4.33.1
(zero `Real`, zero `log`, zero `ℤ`/`ℚ` casts, zero prime lists):

1. `k9_ratio_8_1_no_collision`:
   For all `n < m`, `8 * ∏ i ∈ Finset.Ioc n (n + 9), i ≠ ∏ i ∈ Finset.Ioc m (m + 9), i`,
   proved via the Runge trapping polynomial `Q9 u = u ^ 3 - 10 * u` (`u = n + 5`),
   establishing `(Q9 u - 1) ^ 3 < P9 n < Q9 u ^ 3` and `(2 * Q9 u - 1) ^ 3 < 8 * P9 n < (2 * Q9 u) ^ 3`
   for `u ≥ 19` (`n ≥ 14`), plus exact monotonicity sandwich witnesses for `n ≤ 13`.
2. `k10_square_ratio_runge_bound` and `k10_square_ratios_no_disjoint_collision`:
   Using `Q10 t = 8 * t ^ 5 - 660 * t ^ 3 + 7887 * t` (`t = 2 * n + 11`), every square-ratio
   collision `B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 10), i = A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 10), i`
   with `1 ≤ B < A` and `n < m` satisfies `2 * n + 11 < 40563 * A`. Specializes to all four
   `k = 10` square ratios `(a, b) ∈ {(9, 4), (4, 1), (9, 1), (36, 1)}` to close the entire
   Runge tail `121684 ≤ n` (and sharp per-ratio tails `60839, 40558, 60839, 121684`).
3. `k8_collision_quartic_reduction`:
   Every `k = 8` equal-LCM collision `Finset.lcmInterval m 8 = Finset.lcmInterval n 8` (`n < m`)
   yields `(U, V) = ((2 * n + 9) ^ 2, (2 * m + 9) ^ 2)` on the pure-`ℕ` quartic
   `b * (V - 1) * (V - 9) * (V - 25) * (V - 49) = a * (U - 1) * (U - 9) * (U - 25) * (U - 49)`
   for one of the 13 coprime ratios `a * b ∣ 105`.
-/

namespace Erdos677RungeK9K10Unconditional

open Finset Nat

-- =============================================================================
private def B (k s : ℕ) : ℕ := ∏ i ∈ Ioc s (s + k), i

private lemma B_zero (s : ℕ) : B 0 s = 1 := by
  unfold B; simp

private lemma B_succ (k s : ℕ) : B (k + 1) s = (s + k + 1) * B k s := by
  unfold B
  have hset : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  rw [hset, prod_insert (by simp only [mem_Ioc]; omega)]

private lemma nat_pow_lt_pow_left {a b : ℕ} (hab : a < b) {d : ℕ} (hd : 1 ≤ d) :
    a ^ d < b ^ d :=
  Nat.pow_lt_pow_left hab (by omega)

private lemma pow_lt_pow_cancel {d a b : ℕ} (hd : 1 ≤ d) (h : a ^ d < b ^ d) : a < b := by
  rcases lt_or_ge a b with hab | hba
  · exact hab
  · exfalso
    exact not_lt_of_ge (Nat.pow_le_pow_left hba d) h

private lemma B_strictMono_of_pos {k : ℕ} (hk : 1 ≤ k) {n m : ℕ} (hnm : n < m) :
    B k n < B k m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [B_succ, B_succ]
    cases k with
    | zero => rw [B_zero, B_zero]; omega
    | succ k' =>
      exact mul_lt_mul' (by omega) (ih (by omega)) (by
        unfold B; exact Nat.zero_le _) (by omega)

private lemma B_mono_of_pos {k : ℕ} (hk : 1 ≤ k) {n m : ℕ} (hnm : n ≤ m) :
    B k n ≤ B k m := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (B_strictMono_of_pos hk hlt)

private theorem runge_sandwich_unique {d a b x : ℕ} (hd : 1 ≤ d)
    (ha1 : (a - 1) ^ d < x) (ha2 : x < a ^ d)
    (hb1 : (b - 1) ^ d < x) (hb2 : x < b ^ d) : a = b := by
  have hab : a - 1 < b := pow_lt_pow_cancel hd (lt_trans ha1 hb2)
  have hba : b - 1 < a := pow_lt_pow_cancel hd (lt_trans hb1 ha2)
  omega

-- SECTION 2: PART 1 -- k = 9, R = 8/1 = 2^3 UNCONDITIONAL RUNGE CLOSURE
-- =============================================================================

/-- Explicit expanded 9-term consecutive product `P9 n = (n + 1) * ... * (n + 9)`. -/
private def P9 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) * (n + 9)

/-- Centered degree-3 Runge trapping polynomial `Q9 u = u ^ 3 - 10 * u` (`u = n + 5`). -/
private def Q9 (u : ℕ) : ℕ := u ^ 3 - 10 * u

/-- Centered Runge cube remainder `R9 u = 27 * u ^ 5 - 180 * u ^ 3 - 576 * u`. -/
private def R9 (u : ℕ) : ℕ := 27 * u ^ 5 - 180 * u ^ 3 - 576 * u

private lemma B_9_eq_P9 (n : ℕ) : B 9 n = P9 n := by
  simp only [B_succ, B_zero, mul_one, P9]
  ring

private lemma Q9_shift5 (n : ℕ) :
    Q9 (n + 5) = n ^ 3 + 15 * n ^ 2 + 65 * n + 75 := by
  unfold Q9
  exact Nat.sub_eq_of_eq_add (by ring)

private lemma R9_shift5 (n : ℕ) :
    R9 (n + 5) =
      27 * n ^ 5 + 675 * n ^ 4 + 6570 * n ^ 3 + 31050 * n ^ 2 + 70299 * n + 58995 := by
  unfold R9
  have h1 : 27 * (n + 5) ^ 5 - 180 * (n + 5) ^ 3 =
      27 * n ^ 5 + 675 * n ^ 4 + 6570 * n ^ 3 + 31050 * n ^ 2 + 70875 * n + 61875 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [h1]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- Exact Runge cube identity: `P9 n + R9 (n + 5) = Q9 (n + 5) ^ 3`. -/
private lemma P9_add_R9_eq_Q9_cube (n : ℕ) : P9 n + R9 (n + 5) = Q9 (n + 5) ^ 3 := by
  rw [Q9_shift5, R9_shift5]
  unfold P9
  ring

private lemma cube_lower_of_rem {a x r : ℕ} (ha : 1 ≤ a) (hid : x + r = a ^ 3)
    (hrem : r + 3 * a < 3 * a ^ 2 + 1) : (a - 1) ^ 3 < x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hexp : k ^ 3 + 3 * (k + 1) ^ 2 + 1 = (k + 1) ^ 3 + 3 * (k + 1) := by ring
  simp only [Nat.add_sub_cancel]
  omega

/-- Two-sided Runge cube sandwich `(Q9 u - 1) ^ 3 < P9 n < Q9 u ^ 3` for `u = n + 5 ≥ 19`. -/
private lemma k9_runge_sandwich_one {n : ℕ} (hn : 14 ≤ n) :
    (Q9 (n + 5) - 1) ^ 3 < P9 n ∧ P9 n < Q9 (n + 5) ^ 3 := by
  have hid := P9_add_R9_eq_Q9_cube n
  have hRpos : 0 < R9 (n + 5) := by rw [R9_shift5]; omega
  refine ⟨?_, by omega⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hQ1 : 1 ≤ Q9 (s + 14 + 5) := by rw [Q9_shift5]; omega
  refine cube_lower_of_rem hQ1 (P9_add_R9_eq_Q9_cube (s + 14)) ?_
  have hgap :
      R9 (s + 14 + 5) + 3 * Q9 (s + 14 + 5) +
        (3 * s ^ 6 + 315 * s ^ 5 + 13620 * s ^ 4 + 309687 * s ^ 3 +
         3892944 * s ^ 2 + 25533984 * s + 67797568) =
      3 * Q9 (s + 14 + 5) ^ 2 + 1 := by
    rw [Q9_shift5, R9_shift5]; ring
  omega

/-- Scaled Runge cube sandwich `(2 * Q9 u - 1) ^ 3 < 8 * P9 n < (2 * Q9 u) ^ 3` for `u = n + 5 ≥ 19`. -/
private lemma k9_runge_sandwich_eight {n : ℕ} (hn : 14 ≤ n) :
    (2 * Q9 (n + 5) - 1) ^ 3 < 8 * P9 n ∧ 8 * P9 n < (2 * Q9 (n + 5)) ^ 3 := by
  have hid : 8 * P9 n + 8 * R9 (n + 5) = (2 * Q9 (n + 5)) ^ 3 := by
    have h := P9_add_R9_eq_Q9_cube n
    calc
      8 * P9 n + 8 * R9 (n + 5) = 8 * (P9 n + R9 (n + 5)) := by ring
      _ = 8 * Q9 (n + 5) ^ 3 := by rw [h]
      _ = (2 * Q9 (n + 5)) ^ 3 := by ring
  have hRpos : 0 < 8 * R9 (n + 5) := by rw [R9_shift5]; omega
  refine ⟨?_, by omega⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hQ1 : 1 ≤ 2 * Q9 (s + 14 + 5) := by rw [Q9_shift5]; omega
  refine cube_lower_of_rem hQ1 (by
    have h := P9_add_R9_eq_Q9_cube (s + 14)
    calc
      8 * P9 (s + 14) + 8 * R9 (s + 14 + 5) = 8 * (P9 (s + 14) + R9 (s + 14 + 5)) := by ring
      _ = 8 * Q9 (s + 14 + 5) ^ 3 := by rw [h]
      _ = (2 * Q9 (s + 14 + 5)) ^ 3 := by ring) ?_
  have hgap :
      8 * R9 (s + 14 + 5) + 3 * (2 * Q9 (s + 14 + 5)) +
        (12 * s ^ 6 + 1152 * s ^ 5 + 44220 * s ^ 4 + 849594 * s ^ 3 +
         8205438 * s ^ 2 + 32551098 * s + 8793847) =
      3 * (2 * Q9 (s + 14 + 5)) ^ 2 + 1 := by
    rw [Q9_shift5, R9_shift5]; ring
  omega

private lemma k9_linear_bound_of_Q9_eq {n m : ℕ} (hn : 14 ≤ n)
    (hQ : 2 * Q9 (n + 5) = Q9 (m + 5)) : 3 * (m + 5) < 4 * (n + 5) := by
  rcases lt_or_ge (3 * (m + 5)) (4 * (n + 5)) with hlt | hge
  · exact hlt
  · exfalso
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge
    have hQu : Q9 (s + 14 + 5) + 10 * (s + 14 + 5) = (s + 14 + 5) ^ 3 := by
      rw [Q9_shift5]; ring
    have hQv : Q9 (m + 5) + 10 * (m + 5) = (m + 5) ^ 3 := by
      rw [Q9_shift5]; ring
    have h27 : (3 * (m + 5)) ^ 3 + 540 * (s + 14 + 5) =
        54 * (s + 14 + 5) ^ 3 + 90 * (3 * (m + 5)) := by
      calc
        (3 * (m + 5)) ^ 3 + 540 * (s + 14 + 5)
            = 27 * (m + 5) ^ 3 + 540 * (s + 14 + 5) := by ring
        _ = 27 * (Q9 (m + 5) + 10 * (m + 5)) + 540 * (s + 14 + 5) := by rw [← hQv]
        _ = 54 * (Q9 (s + 14 + 5) + 10 * (s + 14 + 5)) + 90 * (3 * (m + 5)) := by
              rw [← hQ]; ring
        _ = 54 * (s + 14 + 5) ^ 3 + 90 * (3 * (m + 5)) := by rw [hQu]
    rw [hd] at h27
    have hexp :
        (4 * (s + 14 + 5) + d) ^ 3 + 540 * (s + 14 + 5) =
        54 * (s + 14 + 5) ^ 3 + 90 * (4 * (s + 14 + 5) + d) +
          (10 * s ^ 3 + 570 * s ^ 2 + 11010 * s + 72010 +
           (48 * s ^ 2 + 1824 * s + 17238) * d +
           (12 * s + 228) * d ^ 2 + d ^ 3) := by ring
    have hpos : 0 < 10 * s ^ 3 + 570 * s ^ 2 + 11010 * s + 72010 + (48 * s ^ 2 + 1824 * s + 17238) * d + (12 * s + 228) * d ^ 2 + d ^ 3 := by omega
    linarith

private lemma k9_R9_lt_eight_R9 {n m : ℕ} (hn : 14 ≤ n)
    (hlin : 3 * (m + 5) < 4 * (n + 5)) : R9 (m + 5) < 8 * R9 (n + 5) := by
  have hRv_le : R9 (m + 5) ≤ 27 * (m + 5) ^ 5 := by
    have h : R9 (m + 5) + (180 * (m + 5) ^ 3 + 576 * (m + 5)) = 27 * (m + 5) ^ 5 := by
      rw [R9_shift5]; ring
    omega
  have hpow : (3 * (m + 5)) ^ 5 < (4 * (n + 5)) ^ 5 :=
    nat_pow_lt_pow_left hlin (by omega)
  have h243_left : 243 * R9 (m + 5) < 27648 * (n + 5) ^ 5 := by
    calc
      243 * R9 (m + 5) ≤ 243 * (27 * (m + 5) ^ 5) := Nat.mul_le_mul_left 243 hRv_le
      _ = 27 * (3 * (m + 5)) ^ 5 := by ring
      _ < 27 * (4 * (n + 5)) ^ 5 := Nat.mul_lt_mul_of_pos_left hpow (by omega)
      _ = 27648 * (n + 5) ^ 5 := by ring
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h243_right :
      243 * (8 * R9 (s + 14 + 5)) =
      27648 * (s + 14 + 5) ^ 5 +
        (24840 * s ^ 5 + 2359800 * s ^ 4 + 89322480 * s ^ 3 +
         1683830160 * s ^ 2 + 15805785096 * s + 59084922744) := by
    rw [R9_shift5]; ring
  have hpos : 0 < 24840 * s ^ 5 + 2359800 * s ^ 4 + 89322480 * s ^ 3 + 1683830160 * s ^ 2 + 15805785096 * s + 59084922744 := Nat.add_pos_right _ (by norm_num)
  linarith

private lemma k9_ratio_8_1_ge14 {n m : ℕ} (hn : 14 ≤ n) (hnm : n < m) :
    8 * P9 n ≠ P9 m := by
  intro heq
  have hm : 14 ≤ m := by omega
  obtain ⟨h8lo, h8hi⟩ := k9_runge_sandwich_eight hn
  obtain ⟨h1lo, h1hi⟩ := k9_runge_sandwich_one hm
  rw [← heq] at h1lo h1hi
  have hQeq : 2 * Q9 (n + 5) = Q9 (m + 5) :=
    runge_sandwich_unique (d := 3) (by omega) h8lo h8hi h1lo h1hi
  have hReq : 8 * R9 (n + 5) = R9 (m + 5) := by
    have h1 := P9_add_R9_eq_Q9_cube n
    have h2 := P9_add_R9_eq_Q9_cube m
    have hcube : (2 * Q9 (n + 5)) ^ 3 = Q9 (m + 5) ^ 3 := congrArg (fun x => x ^ 3) hQeq
    have h8 : 8 * P9 n + 8 * R9 (n + 5) = (2 * Q9 (n + 5)) ^ 3 := by
      calc
        8 * P9 n + 8 * R9 (n + 5) = 8 * (P9 n + R9 (n + 5)) := by ring
        _ = 8 * Q9 (n + 5) ^ 3 := by rw [h1]
        _ = (2 * Q9 (n + 5)) ^ 3 := by ring
    omega
  have hlin := k9_linear_bound_of_Q9_eq hn hQeq
  have hRlt := k9_R9_lt_eight_R9 hn hlin
  omega

private lemma P9_ne_of_between {n m m0 : ℕ}
    (h1 : P9 m0 < 8 * P9 n) (h2 : 8 * P9 n < P9 (m0 + 1)) : 8 * P9 n ≠ P9 m := by
  intro heq
  rcases le_or_gt m m0 with hle | hgt
  · have hPm : P9 m ≤ P9 m0 := by
      rw [← B_9_eq_P9, ← B_9_eq_P9]
      exact B_mono_of_pos (by omega) hle
    omega
  · have hPm : P9 (m0 + 1) ≤ P9 m := by
      rw [← B_9_eq_P9, ← B_9_eq_P9]
      exact B_mono_of_pos (by omega) hgt
    omega

private lemma k9_ratio_8_1_lt14 {n m : ℕ} (hn : n < 14) : 8 * P9 n ≠ P9 m := by
  interval_cases n
  · exact P9_ne_of_between (m0 := 0) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 2) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 3) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 4) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 6) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 7) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 8) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 9) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 11) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 12) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 13) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 15) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 16) (by unfold P9; norm_num) (by unfold P9; norm_num)
  · exact P9_ne_of_between (m0 := 17) (by unfold P9; norm_num) (by unfold P9; norm_num)

/-- Theorem (Part 1): Unconditional Runge closure for `k = 9, R = 8/1 = 2^3`.
For all `0 ≤ n < m`, `8 * ∏ i ∈ Finset.Ioc n (n + 9), i ≠ ∏ i ∈ Finset.Ioc m (m + 9), i`. -/
private theorem k9_ratio_8_1_no_collision {n m : ℕ} (hnm : n < m) :
    8 * ∏ i ∈ Finset.Ioc n (n + 9), i ≠ ∏ i ∈ Finset.Ioc m (m + 9), i := by
  change 8 * B 9 n ≠ B 9 m
  rw [B_9_eq_P9, B_9_eq_P9]
  by_cases hn : 14 ≤ n
  · exact k9_ratio_8_1_ge14 hn hnm
  · exact k9_ratio_8_1_lt14 (by omega)

-- =============================================================================
-- SECTION 3: PART 2 -- k = 10 SQUARE-RATIO UNCONDITIONAL RUNGE CLOSURE
-- =============================================================================

/-- Explicit expanded 10-term consecutive product `P10 n = (n + 1) * ... * (n + 10)`. -/
private def P10 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) *
  (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10)

/-- Centered degree-5 Runge trapping polynomial `Q10 t = 8 * t ^ 5 - 660 * t ^ 3 + 7887 * t`
(`t = 2 * n + 11`). -/
private def Q10 (t : ℕ) : ℕ := 8 * t ^ 5 - 660 * t ^ 3 + 7887 * t

/-- Centered Runge square remainder `R10 t = 649000 * t ^ 4 - 5457375 * t ^ 2 + 57153600`. -/
private def R10 (t : ℕ) : ℕ := 649000 * t ^ 4 - 5457375 * t ^ 2 + 57153600

private lemma B_10_eq_P10 (n : ℕ) : B 10 n = P10 n := by
  simp only [B_succ, B_zero, mul_one, P10]
  ring

private lemma Q10_shift (n : ℕ) :
    Q10 (2 * n + 11) =
      256 * n ^ 5 + 7040 * n ^ 4 + 72160 * n ^ 3 + 338800 * n ^ 2 + 707894 * n + 496705 := by
  unfold Q10
  have h1 : 8 * (2 * n + 11) ^ 5 - 660 * (2 * n + 11) ^ 3 =
      256 * n ^ 5 + 7040 * n ^ 4 + 72160 * n ^ 3 + 338800 * n ^ 2 + 692120 * n + 409948 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [h1]; ring

private lemma R10_shift (n : ℕ) :
    R10 (2 * n + 11) =
      10384000 * n ^ 4 + 228448000 * n ^ 3 + 1862866500 * n ^ 2 +
        6670427500 * n + 8898820225 := by
  unfold R10
  have h1 : 649000 * (2 * n + 11) ^ 4 - 5457375 * (2 * n + 11) ^ 2 =
      10384000 * n ^ 4 + 228448000 * n ^ 3 + 1862866500 * n ^ 2 +
        6670427500 * n + 8841666625 := by
    apply Nat.sub_eq_of_eq_add
    have hZ : ((649000 * (2 * n + 11) ^ 4 : ℕ) : ℤ) =
        ((10384000 * n ^ 4 + 228448000 * n ^ 3 + 1862866500 * n ^ 2 +
          6670427500 * n + 8841666625 + 5457375 * (2 * n + 11) ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    exact_mod_cast hZ
  have h2 := congrArg (· + 57153600) h1
  have hadd : (8841666625 : ℕ) + 57153600 = 8898820225 := by norm_num
  exact h2.trans ((Nat.add_assoc _ _ _).trans (congrArg _ hadd))

/-- Exact Runge square identity: `65536 * P10 n + R10 (2 * n + 11) = Q10 (2 * n + 11) ^ 2`. -/
private lemma P10_add_R10_eq_Q10_sq (n : ℕ) :
    65536 * P10 n + R10 (2 * n + 11) = Q10 (2 * n + 11) ^ 2 := by
  rw [Q10_shift, R10_shift]
  unfold P10
  ring

private lemma sq_lower_of_rem {a x r : ℕ} (ha : 1 ≤ a) (hid : x + r = a ^ 2)
    (hrem : r + 1 < 2 * a) : (a - 1) ^ 2 < x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hexp : k ^ 2 + 2 * (k + 1) = (k + 1) ^ 2 + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma Q10_add_eq (x : ℕ) :
    Q10 (2 * x + 11) + 660 * (2 * x + 11) ^ 3 =
      8 * (2 * x + 11) ^ 5 + 7887 * (2 * x + 11) := by
  rw [Q10_shift]; ring

private lemma R10_add_eq (x : ℕ) :
    R10 (2 * x + 11) + 5457375 * (2 * x + 11) ^ 2 =
      649000 * (2 * x + 11) ^ 4 + 57153600 := by
  rw [R10_shift]; ring

private lemma Q10_lt_lead (x : ℕ) : Q10 (2 * x + 11) < 8 * (2 * x + 11) ^ 5 := by
  set t := 2 * x + 11
  have h : Q10 t + 660 * t ^ 3 = 8 * t ^ 5 + 7887 * t := Q10_add_eq x
  have ht : 11 ≤ t := by omega
  have h1 : 7887 < 660 * t ^ 2 := by nlinarith
  have h2 : 7887 * t < 660 * t ^ 3 := by
    calc
      7887 * t < (660 * t ^ 2) * t := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = 660 * t ^ 3 := by ring
  omega

private lemma R10_lt_lead (x : ℕ) : R10 (2 * x + 11) < 649000 * (2 * x + 11) ^ 4 := by
  set t := 2 * x + 11
  have h : R10 t + 5457375 * t ^ 2 = 649000 * t ^ 4 + 57153600 := R10_add_eq x
  have ht : 11 ≤ t := by omega
  have h1 : 57153600 < 5457375 * t ^ 2 := by nlinarith
  omega

private lemma Q10_lower_scaled {A x : ℕ} (hA : 1 ≤ A) (ht : 40563 * A ≤ 2 * x + 11) :
    (10 * A - 1) * (8 * (2 * x + 11) ^ 5) < 10 * A * Q10 (2 * x + 11) := by
  set t := 2 * x + 11
  have hQ : Q10 t + 660 * t ^ 3 = 8 * t ^ 5 + 7887 * t := Q10_add_eq x
  have hmul : 10 * A * Q10 t + 6600 * A * t ^ 3 = 80 * A * t ^ 5 + 78870 * A * t := by
    calc
      10 * A * Q10 t + 6600 * A * t ^ 3
          = 10 * A * (Q10 t + 660 * t ^ 3) := by ring
      _ = 10 * A * (8 * t ^ 5 + 7887 * t) := by rw [hQ]
      _ = 80 * A * t ^ 5 + 78870 * A * t := by ring
  have hsub : (10 * A - 1) * (8 * t ^ 5) + 8 * t ^ 5 = 80 * A * t ^ 5 := by
    have h10 : 10 * A - 1 + 1 = 10 * A := by omega
    calc (10 * A - 1) * (8 * t ^ 5) + 8 * t ^ 5 = (10 * A - 1 + 1) * (8 * t ^ 5) := by ring
      _ = 10 * A * (8 * t ^ 5) := by rw [h10]
      _ = 80 * A * t ^ 5 := by ring
  have ht1 : 40563 ≤ t := by nlinarith
  have hdom : 6600 * A < 8 * t ^ 2 := by nlinarith
  have hdom3 : 6600 * A * t ^ 3 < 8 * t ^ 5 := by
    calc
      6600 * A * t ^ 3 < (8 * t ^ 2) * t ^ 3 :=
        Nat.mul_lt_mul_of_pos_right hdom (Nat.pow_pos (by omega))
      _ = 8 * t ^ 5 := by ring
  omega

private lemma R10_lower_scaled {A x : ℕ} (hA : 1 ≤ A) (ht : 40563 * A ≤ 2 * x + 11) :
    (10 * A - 1) * (649000 * (2 * x + 11) ^ 4) < 10 * A * R10 (2 * x + 11) := by
  set t := 2 * x + 11
  have hR : R10 t + 5457375 * t ^ 2 = 649000 * t ^ 4 + 57153600 := R10_add_eq x
  have hmul : 10 * A * R10 t + 54573750 * A * t ^ 2 =
      6490000 * A * t ^ 4 + 571536000 * A := by
    calc
      10 * A * R10 t + 54573750 * A * t ^ 2
          = 10 * A * (R10 t + 5457375 * t ^ 2) := by ring
      _ = 10 * A * (649000 * t ^ 4 + 57153600) := by rw [hR]
      _ = 6490000 * A * t ^ 4 + 571536000 * A := by ring
  have hsub : (10 * A - 1) * (649000 * t ^ 4) + 649000 * t ^ 4 = 6490000 * A * t ^ 4 := by
    have h10 : 10 * A - 1 + 1 = 10 * A := by omega
    calc (10 * A - 1) * (649000 * t ^ 4) + 649000 * t ^ 4 = (10 * A - 1 + 1) * (649000 * t ^ 4) := by ring
      _ = 10 * A * (649000 * t ^ 4) := by rw [h10]
      _ = 6490000 * A * t ^ 4 := by ring
  have ht1 : 40563 ≤ t := by nlinarith
  have hdom : 54573750 * A < 649000 * t ^ 2 := by nlinarith
  have hdom2 : 54573750 * A * t ^ 2 < 649000 * t ^ 4 := by
    calc
      54573750 * A * t ^ 2 < (649000 * t ^ 2) * t ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hdom (Nat.pow_pos (by omega))
      _ = 649000 * t ^ 4 := by ring
  omega

/-- Two-sided Runge square sandwich for `k = 10` whenever `40563 * C ≤ 2 * x + 11`. -/
private lemma k10_runge_sandwich {C x : ℕ} (hC : 1 ≤ C) (ht : 40563 * C ≤ 2 * x + 11) :
    (C * Q10 (2 * x + 11) - 1) ^ 2 < (256 * C) ^ 2 * P10 x ∧
      (256 * C) ^ 2 * P10 x < (C * Q10 (2 * x + 11)) ^ 2 := by
  set t := 2 * x + 11
  have hP : 65536 * P10 x + R10 t = Q10 t ^ 2 := P10_add_R10_eq_Q10_sq x
  have hid : (256 * C) ^ 2 * P10 x + C ^ 2 * R10 t = (C * Q10 t) ^ 2 := by
    calc
      (256 * C) ^ 2 * P10 x + C ^ 2 * R10 t
          = C ^ 2 * (65536 * P10 x + R10 t) := by ring
      _ = C ^ 2 * Q10 t ^ 2 := by rw [hP]
      _ = (C * Q10 t) ^ 2 := by ring
  have hRpos : 0 < C ^ 2 * R10 t := by
    have hR : 0 < R10 t := by dsimp only [t]; rw [R10_shift]; omega
    exact Nat.mul_pos (Nat.pow_pos hC) hR
  refine ⟨?_, by omega⟩
  have hCQ1 : 1 ≤ C * Q10 t := by
    have hQ : 1 ≤ Q10 t := by dsimp only [t]; rw [Q10_shift]; omega
    exact Nat.mul_le_mul hC hQ
  refine sq_lower_of_rem hCQ1 hid ?_
  have hRlt : R10 t < 649000 * t ^ 4 := R10_lt_lead x
  have hRmul : C ^ 2 * R10 t < 649000 * C ^ 2 * t ^ 4 := by
    calc
      C ^ 2 * R10 t < C ^ 2 * (649000 * t ^ 4) := Nat.mul_lt_mul_of_pos_left hRlt (Nat.pow_pos hC)
      _ = 649000 * C ^ 2 * t ^ 4 := by ring
  have hQeq : 2 * C * Q10 t + 1320 * C * t ^ 3 = 16 * C * t ^ 5 + 15774 * C * t := by
    have h : Q10 t + 660 * t ^ 3 = 8 * t ^ 5 + 7887 * t := Q10_add_eq x
    calc
      2 * C * Q10 t + 1320 * C * t ^ 3 = 2 * C * (Q10 t + 660 * t ^ 3) := by ring
      _ = 2 * C * (8 * t ^ 5 + 7887 * t) := by rw [h]
      _ = 16 * C * t ^ 5 + 15774 * C * t := by ring
  have hstep1 : 649008 * C ^ 2 * t ^ 4 ≤ 16 * C * t ^ 5 := by
    calc
      649008 * C ^ 2 * t ^ 4 = (16 * C * t ^ 4) * (40563 * C) := by ring
      _ ≤ (16 * C * t ^ 4) * t := Nat.mul_le_mul_left _ ht
      _ = 16 * C * t ^ 5 := by ring
  have ht1 : 40563 ≤ t := by nlinarith
  have hCt3_pos : 1 ≤ C * t ^ 3 := by
    have : 1 ≤ t ^ 3 := Nat.pow_pos (by omega)
    exact Nat.mul_le_mul hC this
  have hstep2 : 1 + 1320 * C * t ^ 3 < 8 * C ^ 2 * t ^ 4 := by
    have hcoeff : 1321 < 8 * C * t := by nlinarith
    have hCt3 : 1 ≤ C * t ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    calc
      1 + 1320 * C * t ^ 3 ≤ 1321 * (C * t ^ 3) := by linarith
      _ < (8 * C * t) * (C * t ^ 3) := Nat.mul_lt_mul_of_pos_right hcoeff (by omega)
      _ = 8 * C ^ 2 * t ^ 4 := by ring
  have h15 : 0 ≤ 15774 * C * t := Nat.zero_le _
  linarith

private lemma k10_ratio_pow_gap {A B : ℕ} (hB : 1 ≤ B) (hBA : B < A) :
    (10 * A) ^ 9 * B ^ 6 < (10 * A - 1) ^ 9 * A ^ 6 := by
  have hA2 : 2 ≤ A := by omega
  have hBle : B ≤ A - 1 := by omega
  have hBpow : B ^ 6 ≤ (A - 1) ^ 6 := Nat.pow_le_pow_left hBle 6
  have hstep : (10 * A) ^ 3 * (A - 1) ^ 2 < (10 * A - 1) ^ 3 * A ^ 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hA2
    have hsub1 : s + 2 - 1 = s + 1 := by omega
    have hsub2 : 10 * (s + 2) - 1 = 10 * s + 19 := by omega
    rw [hsub1, hsub2]
    have hid :
        (10 * s + 19) ^ 3 * (s + 2) ^ 2 =
        (10 * (s + 2)) ^ 3 * (s + 1) ^ 2 +
          (1700 * s ^ 4 + 12630 * s ^ 3 + 34979 * s ^ 2 + 42756 * s + 19436) := by ring
    omega
  have hcube : ((10 * A) ^ 3 * (A - 1) ^ 2) ^ 3 < ((10 * A - 1) ^ 3 * A ^ 2) ^ 3 :=
    nat_pow_lt_pow_left hstep (by omega)
  calc
    (10 * A) ^ 9 * B ^ 6 ≤ (10 * A) ^ 9 * (A - 1) ^ 6 := Nat.mul_le_mul_left _ hBpow
    _ = ((10 * A) ^ 3 * (A - 1) ^ 2) ^ 3 := by ring
    _ < ((10 * A - 1) ^ 3 * A ^ 2) ^ 3 := hcube
    _ = (10 * A - 1) ^ 9 * A ^ 6 := by ring

/-- Theorem (Part 2a): General `k = 10` square-ratio Runge bound.
For any `1 ≤ B < A` and `n < m`, if `B ^ 2 * ∏ i ∈ Ioc m (m + 10), i = A ^ 2 * ∏ i ∈ Ioc n (n + 10), i`,
then `2 * n + 11 < 40563 * A`. -/
private theorem k10_square_ratio_runge_bound {A B n m : ℕ} (hB : 1 ≤ B) (hBA : B < A) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 10), i = A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 10), i) :
    2 * n + 11 < 40563 * A := by
  change B ^ 2 * Erdos677RungeK9K10Unconditional.B 10 m = A ^ 2 * Erdos677RungeK9K10Unconditional.B 10 n at heq
  rw [B_10_eq_P10, B_10_eq_P10] at heq
  rcases lt_or_ge (2 * n + 11) (40563 * A) with hlt | hge
  · exact hlt
  · exfalso
    set tn := 2 * n + 11
    set tm := 2 * m + 11
    have hA : 1 ≤ A := by omega
    have htm_ge_A : 40563 * A ≤ tm := by omega
    have htm_ge_B : 40563 * B ≤ tm := by nlinarith
    obtain ⟨hAlo, hAhi⟩ :
        (A * Q10 tn - 1) ^ 2 < (256 * A) ^ 2 * P10 n ∧
          (256 * A) ^ 2 * P10 n < (A * Q10 tn) ^ 2 :=
      k10_runge_sandwich hA hge
    obtain ⟨hBlo, hBhi⟩ :
        (B * Q10 tm - 1) ^ 2 < (256 * B) ^ 2 * P10 m ∧
          (256 * B) ^ 2 * P10 m < (B * Q10 tm) ^ 2 :=
      k10_runge_sandwich hB htm_ge_B
    have hscaled : (256 * B) ^ 2 * P10 m = (256 * A) ^ 2 * P10 n := by
      calc
        (256 * B) ^ 2 * P10 m = 65536 * (B ^ 2 * P10 m) := by ring
        _ = 65536 * (A ^ 2 * P10 n) := by rw [heq]
        _ = (256 * A) ^ 2 * P10 n := by ring
    rw [hscaled] at hBlo hBhi
    have hQeq : A * Q10 tn = B * Q10 tm :=
      runge_sandwich_unique (d := 2) (by omega) hAlo hAhi hBlo hBhi
    have hReq : A ^ 2 * R10 tn = B ^ 2 * R10 tm := by
      have h1 : 65536 * P10 n + R10 tn = Q10 tn ^ 2 := P10_add_R10_eq_Q10_sq n
      have h2 : 65536 * P10 m + R10 tm = Q10 tm ^ 2 := P10_add_R10_eq_Q10_sq m
      have hsq : (A * Q10 tn) ^ 2 = (B * Q10 tm) ^ 2 := congrArg (fun x => x ^ 2) hQeq
      have hA_id : (256 * A) ^ 2 * P10 n + A ^ 2 * R10 tn = (A * Q10 tn) ^ 2 := by
        calc
          (256 * A) ^ 2 * P10 n + A ^ 2 * R10 tn = A ^ 2 * (65536 * P10 n + R10 tn) := by ring
          _ = A ^ 2 * Q10 tn ^ 2 := by rw [h1]
          _ = (A * Q10 tn) ^ 2 := by ring
      have hB_id : (256 * B) ^ 2 * P10 m + B ^ 2 * R10 tm = (B * Q10 tm) ^ 2 := by
        calc
          (256 * B) ^ 2 * P10 m + B ^ 2 * R10 tm = B ^ 2 * (65536 * P10 m + R10 tm) := by ring
          _ = B ^ 2 * Q10 tm ^ 2 := by rw [h2]
          _ = (B * Q10 tm) ^ 2 := by ring
      omega
    have hRm_lt : R10 tm ^ 5 < 649000 ^ 5 * tm ^ 20 := by
      have h0 : R10 tm < 649000 * tm ^ 4 := R10_lt_lead m
      have h := nat_pow_lt_pow_left h0 (d := 5) (by omega)
      calc
        R10 tm ^ 5 < (649000 * tm ^ 4) ^ 5 := h
        _ = 649000 ^ 5 * tm ^ 20 := by ring
    have hQm_lo : (10 * A - 1) ^ 4 * 8 ^ 4 * tm ^ 20 * B ^ 4 <
        (10 * A) ^ 4 * (A ^ 4 * 8 ^ 4 * tn ^ 20) := by
      have h10 : (10 * A - 1) * (8 * tm ^ 5) < 10 * A * Q10 tm := Q10_lower_scaled hA htm_ge_A
      have h20 : Q10 tn < 8 * tn ^ 5 := Q10_lt_lead n
      have h1 := nat_pow_lt_pow_left h10 (d := 4) (by omega)
      have h2 := nat_pow_lt_pow_left h20 (d := 4) (by omega)
      have h3 : B ^ 4 * Q10 tm ^ 4 < A ^ 4 * (8 * tn ^ 5) ^ 4 := by
        calc
          B ^ 4 * Q10 tm ^ 4 = (B * Q10 tm) ^ 4 := by ring
          _ = (A * Q10 tn) ^ 4 := by rw [hQeq]
          _ = A ^ 4 * Q10 tn ^ 4 := by ring
          _ < A ^ 4 * (8 * tn ^ 5) ^ 4 := Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos hA)
      calc
        (10 * A - 1) ^ 4 * 8 ^ 4 * tm ^ 20 * B ^ 4
            = ((10 * A - 1) * (8 * tm ^ 5)) ^ 4 * B ^ 4 := by ring
        _ < (10 * A * Q10 tm) ^ 4 * B ^ 4 :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hB)
        _ = (10 * A) ^ 4 * (B ^ 4 * Q10 tm ^ 4) := by ring
        _ < (10 * A) ^ 4 * (A ^ 4 * (8 * tn ^ 5) ^ 4) :=
            Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by omega))
        _ = (10 * A) ^ 4 * (A ^ 4 * 8 ^ 4 * tn ^ 20) := by ring
    have hRn_lo : (10 * A - 1) ^ 5 * 649000 ^ 5 * tn ^ 20 < (10 * A) ^ 5 * R10 tn ^ 5 := by
      have h0 : (10 * A - 1) * (649000 * tn ^ 4) < 10 * A * R10 tn := R10_lower_scaled hA hge
      have h := nat_pow_lt_pow_left h0 (d := 5) (by omega)
      calc
        (10 * A - 1) ^ 5 * 649000 ^ 5 * tn ^ 20 = ((10 * A - 1) * (649000 * tn ^ 4)) ^ 5 := by ring
        _ < (10 * A * R10 tn) ^ 5 := h
        _ = (10 * A) ^ 5 * R10 tn ^ 5 := by ring
    have hAB := k10_ratio_pow_gap hB hBA
    have h10A1_pos : 0 < 10 * A - 1 := by omega
    have hRtn_pos : 0 < R10 tn := by dsimp only [tn]; rw [R10_shift]; omega
    have hchain :
        (10 * A - 1) ^ 9 * (8 ^ 4 * (B ^ 2 * R10 tm) ^ 5) <
        (10 * A - 1) ^ 9 * (8 ^ 4 * (A ^ 2 * R10 tn) ^ 5) := by
      calc
        (10 * A - 1) ^ 9 * (8 ^ 4 * (B ^ 2 * R10 tm) ^ 5)
            = ((10 * A - 1) ^ 5 * ((10 * A - 1) ^ 4 * 8 ^ 4 * B ^ 10)) * R10 tm ^ 5 := by ring
        _ < ((10 * A - 1) ^ 5 * ((10 * A - 1) ^ 4 * 8 ^ 4 * B ^ 10)) *
              (649000 ^ 5 * tm ^ 20) :=
            Nat.mul_lt_mul_of_pos_left hRm_lt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)) (Nat.pow_pos (by omega))))
        _ = ((10 * A - 1) ^ 5 * 649000 ^ 5 * B ^ 6) *
              ((10 * A - 1) ^ 4 * 8 ^ 4 * tm ^ 20 * B ^ 4) := by ring
        _ < ((10 * A - 1) ^ 5 * 649000 ^ 5 * B ^ 6) *
              ((10 * A) ^ 4 * (A ^ 4 * 8 ^ 4 * tn ^ 20)) :=
            Nat.mul_lt_mul_of_pos_left hQm_lo (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega : 0 < 649000))) (Nat.pow_pos (by omega)))
        _ = ((10 * A) ^ 4 * B ^ 6 * A ^ 4 * 8 ^ 4) *
              ((10 * A - 1) ^ 5 * 649000 ^ 5 * tn ^ 20) := by ring
        _ < ((10 * A) ^ 4 * B ^ 6 * A ^ 4 * 8 ^ 4) * ((10 * A) ^ 5 * R10 tn ^ 5) :=
            Nat.mul_lt_mul_of_pos_left hRn_lo (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (by decide))
        _ = ((10 * A) ^ 9 * B ^ 6) * (A ^ 4 * 8 ^ 4 * R10 tn ^ 5) := by ring
        _ < ((10 * A - 1) ^ 9 * A ^ 6) * (A ^ 4 * 8 ^ 4 * R10 tn ^ 5) :=
            Nat.mul_lt_mul_of_pos_right hAB (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)) (Nat.pow_pos (by dsimp only [tn]; rw [R10_shift]; omega)))
        _ = (10 * A - 1) ^ 9 * (8 ^ 4 * (A ^ 2 * R10 tn) ^ 5) := by ring
    rw [hReq] at hchain
    exact Nat.lt_irrefl _ hchain

/-- The four `k = 10` square ratios `(a, b) ∈ {(9, 4), (4, 1), (9, 1), (36, 1)}`. -/
private def isK10SquareRatio (a b : ℕ) : Prop :=
  (a = 9 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨ (a = 36 ∧ b = 1)

/-- Theorem (Part 2b): Exact per-ratio Runge bounds for all four `k = 10` square ratios. -/
private theorem k10_four_square_ratios_runge_bounds {a b n m : ℕ}
    (hrat : isK10SquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 10), i = a * ∏ i ∈ Finset.Ioc n (n + 10), i) :
    (a = 9 ∧ b = 4 ∧ 2 * n + 11 < 40563 * 3) ∨
    (a = 4 ∧ b = 1 ∧ 2 * n + 11 < 40563 * 2) ∨
    (a = 9 ∧ b = 1 ∧ 2 * n + 11 < 40563 * 3) ∨
    (a = 36 ∧ b = 1 ∧ 2 * n + 11 < 40563 * 6) := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    exact ⟨rfl, rfl, k10_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) hnm heq⟩
  · right; left
    exact ⟨rfl, rfl, k10_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) hnm heq⟩
  · right; right; left
    exact ⟨rfl, rfl, k10_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) hnm heq⟩
  · right; right; right
    exact ⟨rfl, rfl, k10_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) hnm heq⟩

/-- Theorem (Part 2c): Unconditional Runge tail closure for all four `k = 10` square ratios.
For `(a, b) ∈ {(9, 4), (4, 1), (9, 1), (36, 1)}`, there are zero disjoint (`n + 10 ≤ m`)
collisions for all `n ≥ 121684` (where `2 * n + 11 ≥ 40563 * 6`). -/
private theorem k10_square_ratios_no_disjoint_collision {a b n m : ℕ}
    (hrat : isK10SquareRatio a b) (hdisj : n + 10 ≤ m) (hn : 121684 ≤ n) :
    b * ∏ i ∈ Finset.Ioc m (m + 10), i ≠ a * ∏ i ∈ Finset.Ioc n (n + 10), i := by
  intro heq
  have hnm : n < m := by omega
  rcases k10_four_square_ratios_runge_bounds hrat hnm heq with
    ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;> omega

-- =============================================================================
end Erdos677RungeK9K10Unconditional

def H1 : Prop :=
  ∀ m n : ℕ, 5000 ≤ m → 1240 ≤ n → n + 10 ≤ m → m + 1 < 4 * (n + 9) →
    8 * ∏ i ∈ Finset.Ioc n (n + 9), i ≠ ∏ i ∈ Finset.Ioc m (m + 9), i →
    Finset.lcmInterval m 9 ≠ Finset.lcmInterval n 9

def H2 : Prop :=
  ∀ m n : ℕ, 5000 ≤ m → 1240 ≤ n → n + 11 ≤ m → m + 1 < 4 * (n + 10) →
    (121684 ≤ n →
      ∀ a b : ℕ, ((a = 9 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨ (a = 36 ∧ b = 1)) →
        b * ∏ i ∈ Finset.Ioc m (m + 10), i ≠ a * ∏ i ∈ Finset.Ioc n (n + 10), i) →
    Finset.lcmInterval m 10 ≠ Finset.lcmInterval n 10

def H3 : Prop :=
  ∀ m n : ℕ, 5000 ≤ m → 1240 ≤ n → n + 12 ≤ m → m + 1 < 4 * (n + 11) →
    Finset.lcmInterval m 11 ≠ Finset.lcmInterval n 11

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 k m n hk9 hk11 hm5 hn1240 hmn hrat
  have hk_cases : k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact h1 m n hm5 hn1240 hmn hrat
      (Erdos677RungeK9K10Unconditional.k9_ratio_8_1_no_collision (by omega))
  · exact h2 m n hm5 hn1240 hmn hrat
      (fun hn a b hab => Erdos677RungeK9K10Unconditional.k10_square_ratios_no_disjoint_collision hab (by omega) hn)
  · exact h3 m n hm5 hn1240 hmn hrat

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
