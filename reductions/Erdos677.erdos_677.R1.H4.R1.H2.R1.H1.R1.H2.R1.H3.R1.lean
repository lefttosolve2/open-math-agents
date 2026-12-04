/-
Erdős Problem #677 — k = 12..16 Unconditional Runge Power-Ratio Bounds (k = 14, 15, 16)
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Bulk Unconditional Runge Height Bounds for k in {14, 15, 16, 18, 20}

Compact, self-contained pure-`ℤ`/`ℕ` formalization in Lean 4.33.1 covering all 11 Runge
families across `k ∈ {14, 15, 16, 18, 20}` (zero `Real`/`log`/`ℚ` casts; all polynomial
identities use universally-quantified free-variable ring lemmas):

1. General pure-`ℤ` Runge squeeze and centered-product infrastructure:
   - `runge_square_squeeze_eq`
   - `runge_cube_squeeze_eq`
   - `prod_Ioc_even_centered`
   - `prod_Ioc_odd_centered`
2. Five unconditional Runge height theorems (covering all 11 Runge families):
   - `k16_ratio_9_1_runge_bound`: `2 * n + 17 < 56646` (1 family: `R = 9/1`)
   - `k18_ratio_8_1_runge_bound`: `2 * n + 19 < 8000` (1 family: `R = 8/1`)
   - `k15_ratio_8_1_runge_bound`: `n + 8 < 20000` (1 family: `R = 8/1`)
   - `k20_square_ratio_runge_bound`: `2 * n + 21 < 3112424` for all 4 square ratios
     `{4/1, 9/1, 9/4, 36/1}` (4 families)
   - `k14_square_ratio_runge_bound`: `2 * n + 15 < 41214000 * A` for all 4 square ratios
     `{4/1, 9/1, 9/4, 36/1}` (4 families)
-/

namespace Erdos677RungeBulkK14ToK20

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

/-- Pure-`ℤ` Runge cube squeeze uniqueness:
if `(a - 1) ^ 3 < x < a ^ 3` and `(b - 1) ^ 3 < x < b ^ 3` with `1 ≤ a, b`, then `a = b`. -/
private theorem runge_cube_squeeze_eq {x a b : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha1 : (a - 1) ^ 3 < x) (ha2 : x < a ^ 3)
    (hb1 : (b - 1) ^ 3 < x) (hb2 : x < b ^ 3) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hle : a ^ 3 ≤ (b - 1) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
    omega
  · have hle : b ^ 3 ≤ (a - 1) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
    omega

/-- Pure-`ℤ` two-interval Runge cube squeeze:
if `(a - 2) ^ 3 < x < a ^ 3` and `(b - 1) ^ 3 < x < b ^ 3` with `2 ≤ a` and `1 ≤ b`,
then `b = a ∨ b = a - 1`. -/
private theorem runge_cube_squeeze_two {x a b : ℤ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ha1 : (a - 2) ^ 3 < x) (ha2 : x < a ^ 3)
    (hb1 : (b - 1) ^ 3 < x) (hb2 : x < b ^ 3) : b = a ∨ b = a - 1 := by
  have h1 : a - 2 < b := by
    by_contra hle
    have hc : b ^ 3 ≤ (a - 2) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
    omega
  have h2 : b - 1 < a := by
    by_contra hle
    have hc : a ^ 3 ≤ (b - 1) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
    omega
  omega

private lemma sq_sub_one_id (a : ℤ) : (a - 1) ^ 2 = a ^ 2 - (2 * a - 1) := by ring

private lemma cube_sub_one_id (a : ℤ) : (a - 1) ^ 3 = a ^ 3 - (3 * a ^ 2 - 3 * a + 1) := by ring

private lemma cube_sub_two_id (a : ℤ) : (a - 2) ^ 3 = a ^ 3 - (6 * a ^ 2 - 12 * a + 8) := by ring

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

private lemma odd_pair_id (n r : ℤ) :
    (n + 1) * (n + 2 * r + 3) =
      (n + r + 2) ^ 2 - (r + 1) ^ 2 := by ring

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

/-- General pure-`ℤ` centered product identity for any odd block length `k = 2 * r + 1`:
`∏ i ∈ Ioc n (n + (2 * r + 1)), (i : ℤ) = (n + r + 1) * ∏ j ∈ range r, ((n + r + 1) ^ 2 - (j + 1) ^ 2)`. -/
private theorem prod_Ioc_odd_centered (r : ℕ) : ∀ n : ℕ,
    ∏ i ∈ Ioc n (n + (2 * r + 1)), (i : ℤ) =
      ((n : ℤ) + (r : ℤ) + 1) *
        ∏ j ∈ range r, (((n : ℤ) + (r : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2) := by
  induction r with
  | zero =>
      intro n
      have h : Ioc n (n + (2 * 0 + 1)) = insert (n + 1) ∅ := by
        ext x; simp only [mem_Ioc, mem_insert, Finset.notMem_empty, or_false]; omega
      rw [h, prod_insert (Finset.notMem_empty _), prod_empty, prod_range_zero]
      push_cast; ring
  | succ r ih =>
      intro n
      have hset : Ioc n (n + (2 * (r + 1) + 1)) =
          insert (n + 1) (insert (n + 2 * r + 3) (Ioc (n + 1) ((n + 1) + (2 * r + 1)))) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot1 : n + 1 ∉ insert (n + 2 * r + 3) (Ioc (n + 1) ((n + 1) + (2 * r + 1))) := by
        simp only [mem_insert, mem_Ioc]; omega
      have hnot2 : n + 2 * r + 3 ∉ Ioc (n + 1) ((n + 1) + (2 * r + 1)) := by
        simp only [mem_Ioc]; omega
      rw [hset, prod_insert hnot1, prod_insert hnot2]
      have hih := ih (n + 1)
      have hcast_t : ((n + 1 : ℕ) : ℤ) + (r : ℤ) + 1 = (n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1 := by
        push_cast; ring
      rw [hcast_t] at hih
      have hpair : ((n + 1 : ℕ) : ℤ) * ((n + 2 * r + 3 : ℕ) : ℤ) =
          ((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - ((r : ℤ) + 1) ^ 2 := by
        push_cast
        have := odd_pair_id (n : ℤ) (r : ℤ)
        linarith
      rw [prod_range_succ]
      calc
        ((n + 1 : ℕ) : ℤ) * (((n + 2 * r + 3 : ℕ) : ℤ) *
            ∏ i ∈ Ioc (n + 1) ((n + 1) + (2 * r + 1)), (i : ℤ))
            = (∏ i ∈ Ioc (n + 1) ((n + 1) + (2 * r + 1)), (i : ℤ)) *
                (((n + 1 : ℕ) : ℤ) * ((n + 2 * r + 3 : ℕ) : ℤ)) := by ring
        _ = (((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) *
              ∏ j ∈ range r, (((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2)) *
              (((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - ((r : ℤ) + 1) ^ 2) := by
              rw [hih, hpair]
        _ = ((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) *
              ((∏ j ∈ range r, (((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2)) *
                (((n : ℤ) + ((r + 1 : ℕ) : ℤ) + 1) ^ 2 - ((r : ℤ) + 1) ^ 2)) := by ring

/-- The four square ratios `{4/1, 9/1, 9/4, 36/1}` shared across `k = 14` and `k = 20`. -/
private def isFourSquareRatio (a b : ℕ) : Prop :=
  (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨ (a = 9 ∧ b = 4) ∨ (a = 36 ∧ b = 1)


-- =============================================================================
-- SECTION 2: k = 16, RATIO 9/1 -- UNCONDITIONAL RUNGE BOUND 2 * n + 17 < 56646
-- =============================================================================

/-- Centered `k = 16` polynomial `P16 S = ∏_{j=0}^7 (S - (2j+1)^2)` (`S = (2 * n + 17) ^ 2`). -/
private def P16 (S : ℤ) : ℤ :=
  (S - 1) * (S - 9) * (S - 25) * (S - 49) *
  (S - 81) * (S - 121) * (S - 169) * (S - 225)

/-- Degree-4 Runge square polynomial for `k = 16`. -/
private def Q16 (S : ℤ) : ℤ :=
  S ^ 4 - 340 * S ^ 3 + 31926 * S ^ 2 - 862580 * S - 2167279

/-- Degree-3 Runge remainder `R16 S = Q16 S ^ 2 - P16 S`. -/
private def R16 (S : ℤ) : ℤ :=
  2139095040 * S ^ 3 - 280506662912 * S ^ 2 + 8679734640640 * S + 588267913216

private lemma prod_range_8_eq (S : ℤ) :
    ∏ j ∈ range 8, (S - (2 * (j : ℤ) + 1) ^ 2) = P16 S := by
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, P16]
  ring

/-- Exact Runge square identity for `k = 16`: `P16 S + R16 S = Q16 S ^ 2`. -/
private lemma P16_add_R16_eq_Q16_sq (S : ℤ) : P16 S + R16 S = Q16 S ^ 2 := by
  unfold P16 Q16 R16; ring


private lemma Q16_pos_shift (s : ℤ) :
    Q16 (s + 3208769316) =
      ((((1) * s + 12835076924) * s + 61777199866873976742) * s + 132152518740108292940252875516) * s + 106011733983102535186759375940893756193 := by
  unfold Q16; ring

private lemma Q16_pos {x : ℤ} (hx : 3208769316 ≤ x) : 0 < Q16 x := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < Q16 x := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, Q16_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma R16_pos_shift (s : ℤ) :
    R16 (s + 3208769316) =
      (((2139095040) * s + 20591587304572715008) * s + 66073652610566910202636926976) * s + 70671702068225868353712736994930458624 := by
  unfold R16; ring

private lemma R16_pos {x : ℤ} (hx : 3208769316 ≤ x) : 0 < R16 x := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < R16 x := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, R16_pos_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma k16_rem1_lt_shift (s : ℤ) :
    2 * Q16 (s + 3208769316) - R16 (s + 3208769316) - 1 =
      ((((2) * s + 23531058808) * s + 102962812429175238476) * s + 198231384869649675677868824056) * s + 141351765897979202019806014886857053761 := by
  unfold Q16 R16; ring

private lemma k16_rem1_lt {x : ℤ} (hx : 3208769316 ≤ x) : R16 x < 2 * Q16 x - 1 := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < 2 * Q16 x - R16 x - 1 := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, k16_rem1_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k16_rem9_lt_shift (s : ℤ) :
    6 * Q16 (s + 3208769316) - 9 * R16 (s + 3208769316) - 1 =
      ((((6) * s + 57758606184) * s + 185338913460089425380) * s + 198252238945547565817784910312) * s + 25085284582395937141622690988409541 := by
  unfold Q16 R16; ring

private lemma k16_rem9_lt {x : ℤ} (hx : 3208769316 ≤ x) : 9 * R16 x < 6 * Q16 x - 1 := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < 6 * Q16 x - 9 * R16 x - 1 := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, k16_rem9_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q16_lt_lead_shift (s : ℤ) :
    (s + 3208769316) ^ 4 - Q16 (s + 3208769316) =
      (((340) * s + 3272944670394) * s + 10502124328882832510468) * s + 11232964656873277715807475160543 := by
  unfold Q16; ring

private lemma Q16_lt_lead {x : ℤ} (hx : 3208769316 ≤ x) : Q16 x < x ^ 4 := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < x ^ 4 - Q16 x := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, Q16_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q16_gt_scaled_shift (s : ℤ) :
    256 * Q16 (s + 3208769316) - 250 * (s + 3208769316) ^ 4 =
      ((((6) * s + 77010376544) * s + 370662380965076261952) * s + 792912486909567536933389636096) * s + 636067595657450992801127303776572401408 := by
  unfold Q16; ring

private lemma Q16_gt_scaled {x : ℤ} (hx : 3208769316 ≤ x) : 250 * x ^ 4 < 256 * Q16 x := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < 256 * Q16 x - 250 * x ^ 4 := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, Q16_gt_scaled_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R16_lt_lead_shift (s : ℤ) :
    2139095040 * (s + 3208769316) ^ 3 - R16 (s + 3208769316) =
      ((280506662912) * s + 1800162337091426975744) * s + 2888152821613276689668784521216 := by
  unfold R16; ring

private lemma R16_lt_lead {x : ℤ} (hx : 3208769316 ≤ x) : R16 x < 2139095040 * x ^ 3 := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < 2139095040 * x ^ 3 - R16 x := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, R16_lt_lead_shift]
    exact horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R16_gt_scaled_shift (s : ℤ) :
    243 * R16 (s + 3208769316) - 64 * 2139095040 * (s + 3208769316) ^ 3 =
      (((382898012160) * s + 3685894109566089560064) * s + 11827183702081087352420683481088) * s + 12650234485370649852064871783290342735872 := by
  unfold R16; ring

private lemma R16_gt_scaled {x : ℤ} (hx : 3208769316 ≤ x) : 64 * 2139095040 * x ^ 3 < 243 * R16 x := by
  have hs : 0 ≤ x - 3208769316 := by omega
  have hpos : 0 < 243 * R16 x - 64 * 2139095040 * x ^ 3 := by
    have heq : x = (x - 3208769316) + 3208769316 := by omega
    rw [heq, R16_gt_scaled_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k16_scale9_id (p q r : ℤ) (h : p + r = q ^ 2) :
    9 * p + 9 * r = (3 * q) ^ 2 := by
  have h1 : 9 * (p + r) = (3 * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k16_pow4_id (u v : ℤ) :
    (4 * u) ^ 4 = 256 * u ^ 4 ∧ (3 * v) ^ 4 = 81 * v ^ 4 := ⟨by ring, by ring⟩

private lemma k16_pow3_id (u v : ℤ) :
    (3 * v) ^ 3 = 27 * v ^ 3 ∧ (4 * u) ^ 3 = 64 * u ^ 3 := ⟨by ring, by ring⟩

private lemma k16_core {u v : ℤ} (hu : 3208769316 ≤ u) (huv : u < v)
    (heq : P16 v = 9 * P16 u) : False := by
  have hv : 3208769316 ≤ v := by omega
  have hQu : 1 ≤ Q16 u := by have := Q16_pos hu; omega
  have hQv : 1 ≤ Q16 v := by have := Q16_pos hv; omega
  have hRu : 0 < R16 u := R16_pos hu
  have hRv : 0 < R16 v := R16_pos hv
  have hid_u := P16_add_R16_eq_Q16_sq u
  have hid_v := P16_add_R16_eq_Q16_sq v
  have hid_9u := k16_scale9_id (P16 u) (Q16 u) (R16 u) hid_u
  have hrem_v := k16_rem1_lt hv
  have hrem_9u := k16_rem9_lt hu
  have hsq_v := sq_sub_one_id (Q16 v)
  have hsq_3u := sq_sub_one_id (3 * Q16 u)
  have hQeq : 3 * Q16 u = Q16 v :=
    runge_square_squeeze_eq (x := 9 * P16 u) (by omega) hQv
      (by omega) (by omega) (by rw [← heq]; omega) (by rw [← heq]; omega)
  have hReq : 9 * R16 u = R16 v := by
    have hsq : (3 * Q16 u) ^ 2 = Q16 v ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hlin : 3 * v < 4 * u := by
    by_contra hge
    have hle : (4 * u) ^ 4 ≤ (3 * v) ^ 4 := int_pow_le_pow_left (by omega) (by omega) 4
    obtain ⟨h4, h3⟩ := k16_pow4_id u v
    rw [h4, h3] at hle
    have hQu_lt : Q16 u < u ^ 4 := Q16_lt_lead hu
    have hQv_gt : 250 * v ^ 4 < 256 * Q16 v := Q16_gt_scaled hv
    have hu4 : 0 < u ^ 4 := int_pow_pos (by omega) 4
    omega
  have hpow3 : (3 * v) ^ 3 < (4 * u) ^ 3 := int_pow_lt_pow_left (by omega) hlin (by omega)
  obtain ⟨hp3v, hp4u⟩ := k16_pow3_id u v
  have hRv_lt : R16 v < 2139095040 * v ^ 3 := R16_lt_lead hv
  have hRu_gt : 64 * 2139095040 * u ^ 3 < 243 * R16 u := R16_gt_scaled hu
  have h27v : 27 * R16 v < 64 * 2139095040 * u ^ 3 := by
    have h1 : 27 * R16 v < 27 * (2139095040 * v ^ 3) := mul_lt_mul_of_pos_left hRv_lt (by norm_num)
    have h2 : 2139095040 * (3 * v) ^ 3 < 2139095040 * (4 * u) ^ 3 :=
      mul_lt_mul_of_pos_left hpow3 (by norm_num)
    rw [hp3v, hp4u] at h2
    omega
  omega

/-- Theorem 1 (`k = 16`, `R = 9/1`): Every collision `∏ Ioc m (m+16) = 9 * ∏ Ioc n (n+16)`
with `n < m` satisfies `2 * n + 17 < 56646`. -/
private theorem k16_ratio_9_1_runge_bound {n m : ℕ} (hnm : n < m)
    (heq : ∏ i ∈ Finset.Ioc m (m + 16), i = 9 * ∏ i ∈ Finset.Ioc n (n + 16), i) :
    2 * n + 17 < 56646 := by
  by_contra hge
  have hcast : ((∏ i ∈ Ioc m (m + 16), i : ℕ) : ℤ) =
      9 * ((∏ i ∈ Ioc n (n + 16), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 16, nat_cast_prod_Ioc n 16] at hcast
  have hm_eq := prod_Ioc_even_centered 8 m
  have hn_eq := prod_Ioc_even_centered 8 n
  rw [show (2 * 8 : ℕ) = 16 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 16 * ∏ i ∈ Ioc m (m + 16), (i : ℤ) = P16 ((2 * (m : ℤ) + 17) ^ 2) := by
    rw [hm_eq, ← prod_range_8_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 16 * ∏ i ∈ Ioc n (n + 16), (i : ℤ) = P16 ((2 * (n : ℤ) + 17) ^ 2) := by
    rw [hn_eq, ← prod_range_8_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : P16 ((2 * (m : ℤ) + 17) ^ 2) = 9 * P16 ((2 * (n : ℤ) + 17) ^ 2) := by
    rw [← hPm, ← hPn, hcast]; ring
  have hu : (3208769316 : ℤ) ≤ (2 * (n : ℤ) + 17) ^ 2 := by
    have h1 : (56646 : ℤ) ^ 2 ≤ (2 * (n : ℤ) + 17) ^ 2 :=
      int_pow_le_pow_left (by norm_num) (by omega) 2
    have h2 : (56646 : ℤ) ^ 2 = 3208769316 := by norm_num
    omega
  have huv : (2 * (n : ℤ) + 17) ^ 2 < (2 * (m : ℤ) + 17) ^ 2 :=
    int_pow_lt_pow_left (by omega) (by omega) (by omega)
  exact k16_core hu huv hPeq


-- =============================================================================
-- SECTION 3: k = 18, RATIO 8/1 -- UNCONDITIONAL RUNGE BOUND 2 * n + 19 < 8000
-- =============================================================================

/-- Centered `k = 18` polynomial `P18 S = ∏_{j=0}^8 (S - (2j+1)^2)` (`S = (2 * n + 19) ^ 2`). -/
private def P18 (S : ℤ) : ℤ :=
  (S - 1) * (S - 9) * (S - 25) * (S - 49) * (S - 81) *
  (S - 121) * (S - 169) * (S - 225) * (S - 289)

/-- Degree-3 Runge cube polynomial for `k = 18`. -/
private def Q18 (S : ℤ) : ℤ :=
  S ^ 3 - 323 * S ^ 2 + 20995 * S - 303297

/-- Degree-5 Runge cube remainder `R18 S = Q18 S ^ 3 - P18 S`. -/
private def R18 (S : ℤ) : ℤ :=
  107163648 * S ^ 5 - 41686659072 * S ^ 4 + 4875160117248 * S ^ 3 -
  229165531914240 * S ^ 2 + 4361922424074240 * S - 26712557055848448

private lemma prod_range_9_eq (S : ℤ) :
    ∏ j ∈ range 9, (S - (2 * (j : ℤ) + 1) ^ 2) = P18 S := by
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, P18]
  ring

/-- Exact Runge cube identity for `k = 18`: `P18 S + R18 S = Q18 S ^ 3`. -/
private lemma P18_add_R18_eq_Q18_cube (S : ℤ) : P18 S + R18 S = Q18 S ^ 3 := by
  unfold P18 Q18 R18; ring


private lemma Q18_pos_shift (s : ℤ) :
    Q18 (s + 64000000) =
      (((1) * s + 191999677) * s + 12287958656020995) * s + 262142676993343679696703 := by
  unfold Q18; ring

private lemma Q18_pos {x : ℤ} (hx : 64000000 ≤ x) : 0 < Q18 x := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < Q18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, Q18_pos_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma R18_pos_shift (s : ℤ) :
    R18 (s + 64000000) =
      (((((107163648) * s + 34292325673340928) * s + 4389412350300152728117248) * s + 280922048922722677041346084085760) * s + 8989494637649522856715559700899704074240) * s + 115065391485208375731562120154281388194304151552 := by
  unfold R18; ring

private lemma R18_pos {x : ℤ} (hx : 64000000 ≤ x) : 0 < R18 x := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < R18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, R18_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma k18_rem1_lt_shift (s : ℤ) :
    3 * Q18 (s + 64000000) ^ 2 - 3 * Q18 (s + 64000000) + 1 - R18 (s + 64000000) =
      ((((((3) * s + 1044834414) * s + 150027054167098029) * s + 11339148269332220221374657) * s + 474047590737345122029101586074870) * s + 10337695623587716396177213439622729539685) * s + 91090957818501177528915648181213883372863968967 := by
  unfold Q18 R18; ring

private lemma k18_rem1_lt {x : ℤ} (hx : 64000000 ≤ x) : R18 x < 3 * Q18 x ^ 2 - 3 * Q18 x + 1 := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 3 * Q18 x ^ 2 - 3 * Q18 x + 1 - R18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, k18_rem1_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k18_rem8_two_lt_shift (s : ℤ) :
    24 * Q18 (s + 64000000) ^ 2 - 24 * Q18 (s + 64000000) + 8 - 8 * R18 (s + 64000000) =
      ((((((24) * s + 8358675312) * s + 1200216433336784232) * s + 90713186154657761770997256) * s + 3792380725898760976232812688598960) * s + 82701564988701731169417707516981836317480) * s + 728727662548009420231325185449711066982911751736 := by
  unfold Q18 R18; ring

private lemma k18_rem8_two_lt {x : ℤ} (hx : 64000000 ≤ x) : 8 * R18 x < 24 * Q18 x ^ 2 - 24 * Q18 x + 8 := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 24 * Q18 x ^ 2 - 24 * Q18 x + 8 - 8 * R18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, k18_rem8_two_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k18_caseB_gap_shift (s : ℤ) :
    12 * Q18 (s + 64000000) ^ 2 - 6 * Q18 (s + 64000000) + 1 - 7 * R18 (s + 64000000) =
      ((((((12) * s + 3857846712) * s + 497231239648369332) * s + 32188356026428422701146890) * s + 1053424216181212456992369244040262) * s + 14382298581402297014562248383543742061990) * s + 19167656818379582920977805118073328970621601427 := by
  unfold Q18 R18; ring

private lemma k18_caseB_gap {x : ℤ} (hx : 64000000 ≤ x) : 7 * R18 x < 12 * Q18 x ^ 2 - 6 * Q18 x + 1 := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 12 * Q18 x ^ 2 - 6 * Q18 x + 1 - 7 * R18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, k18_caseB_gap_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q18_lt_lead_shift (s : ℤ) :
    (s + 64000000) ^ 3 - Q18 (s + 64000000) =
      ((323) * s + 41343979005) * s + 1323006656320303297 := by
  unfold Q18; ring

private lemma Q18_lt_lead {x : ℤ} (hx : 64000000 ≤ x) : Q18 x < x ^ 3 := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < x ^ 3 - Q18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, Q18_lt_lead_shift]
    exact horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q18_gt_60_64_shift (s : ℤ) :
    64 * Q18 (s + 64000000) - 60 * (s + 64000000) ^ 3 =
      (((4) * s + 767979328) * s + 49149353985343680) * s + 1048491327573995500588992 := by
  unfold Q18; ring

private lemma Q18_gt_60_64 {x : ℤ} (hx : 64000000 ≤ x) : 60 * x ^ 3 < 64 * Q18 x := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 64 * Q18 x - 60 * x ^ 3 := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, Q18_gt_60_64_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q18_caseB_lo_shift (s : ℤ) :
    128 * Q18 (s + 64000000) - 125 * (s + 64000000) ^ 3 - 64 =
      (((3) * s + 575958656) * s + 36858707970687360) * s + 786262655147991001177920 := by
  unfold Q18; ring

private lemma Q18_caseB_lo {x : ℤ} (hx : 64000000 ≤ x) : 125 * x ^ 3 < 64 * (2 * Q18 x - 1) := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 128 * Q18 x - 125 * x ^ 3 - 64 := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, Q18_caseB_lo_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R18_lt_lead_shift (s : ℤ) :
    107163648 * (s + 64000000) ^ 5 - R18 (s + 64000000) =
      ((((41686659072) * s + 10671779847271882752) * s + 1024490397322958653915914240) * s + 43711570317143284440299100295925760) * s + 699384805576268437879845718611805695848448 := by
  unfold R18; ring

private lemma R18_lt_lead {x : ℤ} (hx : 64000000 ≤ x) : R18 x < 107163648 * x ^ 5 := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 107163648 * x ^ 5 - R18 x := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, R18_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R18_gt_scaled_shift (s : ℤ) :
    1944 * R18 (s + 64000000) - 1024 * 107163648 * (s + 64000000) ^ 5 =
      (((((98590556160) * s + 31548896932334764032) * s + 4038248434373576903459930112) * s + 258447235930738004168376787462717440) * s + 8270290305989556273455048058549024720322560) * s + 105859443996350795574156761579923018649727270617088 := by
  unfold R18; ring

private lemma R18_gt_scaled {x : ℤ} (hx : 64000000 ≤ x) : 1024 * 107163648 * x ^ 5 < 1944 * R18 x := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 1944 * R18 x - 1024 * 107163648 * x ^ 5 := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, R18_gt_scaled_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R18_gt_99_100_shift (s : ℤ) :
    100 * R18 (s + 64000000) - 99 * 107163648 * (s + 64000000) ^ 5 =
      (((((107163648) * s + 34288198694092800) * s + 4388355844095272811724800) * s + 280820624373387704134608408576000) * s + 8985167192188125671555970089970407424000) * s + 114996152389456325156212015428138819430415155200 := by
  unfold R18; ring

private lemma R18_gt_99_100 {x : ℤ} (hx : 64000000 ≤ x) : 99 * 107163648 * x ^ 5 < 100 * R18 x := by
  have hs : 0 ≤ x - 64000000 := by omega
  have hpos : 0 < 100 * R18 x - 99 * 107163648 * x ^ 5 := by
    have heq : x = (x - 64000000) + 64000000 := by omega
    rw [heq, R18_gt_99_100_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k18_scale8_id (p q r : ℤ) (h : p + r = q ^ 3) :
    8 * p + 8 * r = (2 * q) ^ 3 := by
  have h1 : 8 * (p + r) = (2 * q) ^ 3 := by rw [h]; ring
  linarith

private lemma k18_two_cube_diff (q : ℤ) :
    (2 * q) ^ 3 - (2 * q - 1) ^ 3 = 12 * q ^ 2 - 6 * q + 1 := by ring

private lemma k18_pow3_id (u v : ℤ) :
    (4 * u) ^ 3 = 64 * u ^ 3 ∧ (3 * v) ^ 3 = 27 * v ^ 3 := ⟨by ring, by ring⟩

private lemma k18_pow3_54_id (u v : ℤ) :
    (5 * u) ^ 3 = 125 * u ^ 3 ∧ (4 * v) ^ 3 = 64 * v ^ 3 := ⟨by ring, by ring⟩

private lemma k18_pow5_34_id (u v : ℤ) :
    (3 * v) ^ 5 = 243 * v ^ 5 ∧ (4 * u) ^ 5 = 1024 * u ^ 5 := ⟨by ring, by ring⟩

private lemma k18_pow5_54_id (u v : ℤ) :
    (5 * u) ^ 5 = 3125 * u ^ 5 ∧ (4 * v) ^ 5 = 1024 * v ^ 5 := ⟨by ring, by ring⟩

private lemma k18_core {u v : ℤ} (hu : 64000000 ≤ u) (huv : u < v)
    (heq : P18 v = 8 * P18 u) : False := by
  have hv : 64000000 ≤ v := by omega
  have hQu : 1 ≤ Q18 u := by have := Q18_pos hu; omega
  have hQv : 1 ≤ Q18 v := by have := Q18_pos hv; omega
  have hRu : 0 < R18 u := R18_pos hu
  have hRv : 0 < R18 v := R18_pos hv
  have hid_u := P18_add_R18_eq_Q18_cube u
  have hid_v := P18_add_R18_eq_Q18_cube v
  have hid_8u := k18_scale8_id (P18 u) (Q18 u) (R18 u) hid_u
  have hrem_v := k18_rem1_lt hv
  have hrem_8u := k18_rem8_two_lt hu
  have hcb_v := cube_sub_one_id (Q18 v)
  have hcb_2u := cube_sub_two_id (2 * Q18 u)
  have hcb_2u_simp : 6 * (2 * Q18 u) ^ 2 - 12 * (2 * Q18 u) + 8 =
      24 * Q18 u ^ 2 - 24 * Q18 u + 8 := by ring
  have hcases : Q18 v = 2 * Q18 u ∨ Q18 v = 2 * Q18 u - 1 :=
    runge_cube_squeeze_two (x := 8 * P18 u) (by omega) hQv
      (by omega) (by omega) (by rw [← heq]; omega) (by rw [← heq]; omega)
  rcases hcases with hQeq | hQeq1
  · have hReq : 8 * R18 u = R18 v := by
      have hc : Q18 v ^ 3 = (2 * Q18 u) ^ 3 := congrArg (fun z => z ^ 3) hQeq
      omega
    have hlin : 3 * v < 4 * u := by
      by_contra hge
      have hle : (4 * u) ^ 3 ≤ (3 * v) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
      obtain ⟨h4, h3⟩ := k18_pow3_id u v
      rw [h4, h3] at hle
      have hQu_lt : Q18 u < u ^ 3 := Q18_lt_lead hu
      have hQv_gt : 60 * v ^ 3 < 64 * Q18 v := Q18_gt_60_64 hv
      have hu3 : 0 < u ^ 3 := int_pow_pos (by omega) 3
      omega
    have hpow5 : (3 * v) ^ 5 < (4 * u) ^ 5 := int_pow_lt_pow_left (by omega) hlin (by omega)
    obtain ⟨hp3v, hp4u⟩ := k18_pow5_34_id u v
    have hRv_lt : R18 v < 107163648 * v ^ 5 := R18_lt_lead hv
    have hRu_gt : 1024 * 107163648 * u ^ 5 < 1944 * R18 u := R18_gt_scaled hu
    have h243v : 243 * R18 v < 1024 * 107163648 * u ^ 5 := by
      have h1 : 243 * R18 v < 243 * (107163648 * v ^ 5) := mul_lt_mul_of_pos_left hRv_lt (by norm_num)
      have h2 : 107163648 * (3 * v) ^ 5 < 107163648 * (4 * u) ^ 5 :=
        mul_lt_mul_of_pos_left hpow5 (by norm_num)
      rw [hp3v, hp4u] at h2
      omega
    omega
  · have hRdiff : 8 * R18 u - R18 v = 12 * Q18 u ^ 2 - 6 * Q18 u + 1 := by
      have hc : Q18 v ^ 3 = (2 * Q18 u - 1) ^ 3 := congrArg (fun z => z ^ 3) hQeq1
      have htd := k18_two_cube_diff (Q18 u)
      omega
    have hlin54 : 5 * u < 4 * v := by
      by_contra hge
      have hle : (4 * v) ^ 3 ≤ (5 * u) ^ 3 := int_pow_le_pow_left (by omega) (by omega) 3
      obtain ⟨h5, h4⟩ := k18_pow3_54_id u v
      rw [h5, h4] at hle
      have hQv_lt : Q18 v < v ^ 3 := Q18_lt_lead hv
      have hQu_lo : 125 * u ^ 3 < 64 * (2 * Q18 u - 1) := Q18_caseB_lo hu
      omega
    have hpow5 : (5 * u) ^ 5 < (4 * v) ^ 5 := int_pow_lt_pow_left (by omega) hlin54 (by omega)
    obtain ⟨hp5u, hp4v⟩ := k18_pow5_54_id u v
    have hRu_lt : R18 u < 107163648 * u ^ 5 := R18_lt_lead hu
    have hRv_gt : 99 * 107163648 * v ^ 5 < 100 * R18 v := R18_gt_99_100 hv
    have hu5 : 0 < u ^ 5 := int_pow_pos (by omega) 5
    have hRu_lt_Rv : R18 u < R18 v := by
      have h1 : 102400 * R18 u < 102400 * (107163648 * u ^ 5) :=
        mul_lt_mul_of_pos_left hRu_lt (by norm_num)
      have h2 : 99 * 107163648 * (5 * u) ^ 5 < 99 * 107163648 * (4 * v) ^ 5 :=
        mul_lt_mul_of_pos_left hpow5 (by norm_num)
      rw [hp5u, hp4v] at h2
      have h3 : 1024 * (99 * 107163648 * v ^ 5) < 1024 * (100 * R18 v) :=
        mul_lt_mul_of_pos_left hRv_gt (by norm_num)
      omega
    have hgap := k18_caseB_gap hu
    omega

/-- Theorem 2 (`k = 18`, `R = 8/1`): Every collision `∏ Ioc m (m+18) = 8 * ∏ Ioc n (n+18)`
with `n < m` satisfies `2 * n + 19 < 8000`. -/
private theorem k18_ratio_8_1_runge_bound {n m : ℕ} (hnm : n < m)
    (heq : ∏ i ∈ Finset.Ioc m (m + 18), i = 8 * ∏ i ∈ Finset.Ioc n (n + 18), i) :
    2 * n + 19 < 8000 := by
  by_contra hge
  have hcast : ((∏ i ∈ Ioc m (m + 18), i : ℕ) : ℤ) =
      8 * ((∏ i ∈ Ioc n (n + 18), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 18, nat_cast_prod_Ioc n 18] at hcast
  have hm_eq := prod_Ioc_even_centered 9 m
  have hn_eq := prod_Ioc_even_centered 9 n
  rw [show (2 * 9 : ℕ) = 18 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 18 * ∏ i ∈ Ioc m (m + 18), (i : ℤ) = P18 ((2 * (m : ℤ) + 19) ^ 2) := by
    rw [hm_eq, ← prod_range_9_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 18 * ∏ i ∈ Ioc n (n + 18), (i : ℤ) = P18 ((2 * (n : ℤ) + 19) ^ 2) := by
    rw [hn_eq, ← prod_range_9_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : P18 ((2 * (m : ℤ) + 19) ^ 2) = 8 * P18 ((2 * (n : ℤ) + 19) ^ 2) := by
    rw [← hPm, ← hPn, hcast]; ring
  have hu : (64000000 : ℤ) ≤ (2 * (n : ℤ) + 19) ^ 2 := by
    have h1 : (8000 : ℤ) ^ 2 ≤ (2 * (n : ℤ) + 19) ^ 2 :=
      int_pow_le_pow_left (by norm_num) (by omega) 2
    have h2 : (8000 : ℤ) ^ 2 = 64000000 := by norm_num
    omega
  have huv : (2 * (n : ℤ) + 19) ^ 2 < (2 * (m : ℤ) + 19) ^ 2 :=
    int_pow_lt_pow_left (by omega) (by omega) (by omega)
  exact k18_core hu huv hPeq


-- =============================================================================
-- SECTION 4: k = 15, RATIO 8/1 -- UNCONDITIONAL RUNGE BOUND n + 8 < 20000
-- =============================================================================

/-- Centered `k = 15` polynomial `P15 t = t * ∏_{j=1}^7 (t^2 - j^2)` (`t = n + 8`). -/
private def P15 (t : ℤ) : ℤ :=
  t * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9) * (t ^ 2 - 16) *
  (t ^ 2 - 25) * (t ^ 2 - 36) * (t ^ 2 - 49)

/-- Degree-5 Runge cube polynomial for `k = 15`. -/
private def Q15 (t : ℤ) : ℤ :=
  9 * t ^ 5 - 420 * t ^ 3 + 2786 * t

/-- Degree-9 Runge cube remainder `R15 t = Q15 t ^ 3 - 729 * P15 t`. -/
private def R15 (t : ℤ) : ℤ :=
  2416500 * t ^ 9 - 120700125 * t ^ 7 + 1367742600 * t ^ 5 -
  6370741000 * t ^ 3 + 18517766400 * t

private lemma prod_range_7_odd_eq (t : ℤ) :
    t * ∏ j ∈ range 7, (t ^ 2 - ((j : ℤ) + 1) ^ 2) = P15 t := by
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, P15]
  ring

/-- Exact Runge cube identity for `k = 15`: `729 * P15 t + R15 t = Q15 t ^ 3`. -/
private lemma P15_add_R15_eq_Q15_cube (t : ℤ) : 729 * P15 t + R15 t = Q15 t ^ 3 := by
  unfold P15 Q15 R15; ring


private lemma Q15_pos_shift (s : ℤ) :
    Q15 (s + 20000) =
      (((((9) * s + 900000) * s + 35999999580) * s + 719999974800000) * s + 7199999496000002786) * s + 28799996640000055720000 := by
  unfold Q15; ring

private lemma Q15_pos {x : ℤ} (hx : 20000 ≤ x) : 0 < Q15 x := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < Q15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, Q15_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma R15_pos_shift (s : ℤ) :
    R15 (s + 20000) =
      (((((((((2416500) * s + 434970000000) * s + 34797599879299875) * s + 1623887983101982500000) * s + 48716638986118951367742600) * s + 974332766203965136774260000000) * s + 12991103324079305470970393629259000) * s + 111352311888951709419407617755540000000) * s + 556761545926345094194072355110818517766400) * s + 1237247845503844376776269034072370355328000000 := by
  unfold R15; ring

private lemma R15_pos {x : ℤ} (hx : 20000 ≤ x) : 0 < R15 x := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < R15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, R15_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma k15_rem1_lt_shift (s : ℤ) :
    3 * Q15 (s + 20000) ^ 2 - 3 * Q15 (s + 20000) + 1 - R15 (s + 20000) =
      ((((((((((243) * s + 46183500) * s + 3939029977320) * s + 198482396491900125) * s + 6540911762882018179644) * s + 147238550853241130189537373) * s + 2291586979780038941089730279280) * s + 24333692611664803272068936713142260) * s + 168583647468489921726173372516558885388) * s + 687398221830467954970481381851624897745242) * s + 1251071573888199120438521250747023799704840001 := by
  unfold Q15 R15; ring

private lemma k15_rem1_lt {x : ℤ} (hx : 20000 ≤ x) : R15 x < 3 * Q15 x ^ 2 - 3 * Q15 x + 1 := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 3 * Q15 x ^ 2 - 3 * Q15 x + 1 - R15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, k15_rem1_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k15_rem8_lt_shift (s : ℤ) :
    12 * Q15 (s + 20000) ^ 2 - 6 * Q15 (s + 20000) + 1 - 8 * R15 (s + 20000) =
      ((((((((((972) * s + 175068000) * s + 14016239909280) * s + 654739186450401000) * s + 19668095119120142718576) * s + 394087647468488715287179146) * s + 5269016854304295217261886517120) * s + 45370357150341991204394388335530520) * s + 228925342318152849227067339043924341552) * s + 522546703616491443105679306960201519932084) * s + 55294913537418974649181666678453777841680001 := by
  unfold Q15 R15; ring

private lemma k15_rem8_lt {x : ℤ} (hx : 20000 ≤ x) : 8 * R15 x < 12 * Q15 x ^ 2 - 6 * Q15 x + 1 := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 12 * Q15 x ^ 2 - 6 * Q15 x + 1 - 8 * R15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, k15_rem8_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q15_lt_lead_shift (s : ℤ) :
    9 * (s + 20000) ^ 5 - Q15 (s + 20000) =
      (((420) * s + 25200000) * s + 503999997214) * s + 3359999944280000 := by
  unfold Q15; ring

private lemma Q15_lt_lead {x : ℤ} (hx : 20000 ≤ x) : Q15 x < 9 * x ^ 5 := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 9 * x ^ 5 - Q15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, Q15_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q15_gt_scaled_shift (s : ℤ) :
    7776 * Q15 (s + 20000) - 63000 * (s + 20000) ^ 5 =
      (((((6984) * s + 698400000) * s + 27935996734080) * s + 558719804044800000) * s + 5587196080896021663936) * s + 22348773872640433278720000 := by
  unfold Q15; ring

private lemma Q15_gt_scaled {x : ℤ} (hx : 20000 ≤ x) : 63000 * x ^ 5 < 7776 * Q15 x := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 7776 * Q15 x - 63000 * x ^ 5 := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, Q15_gt_scaled_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R15_lt_lead_shift (s : ℤ) :
    2416500 * (s + 20000) ^ 9 - R15 (s + 20000) =
      (((((((120700125) * s + 16898017500000) * s + 1013881048632257400) * s + 33796034863225740000000) * s + 675920694529029606370741000) * s + 8111048290580592382244460000000) * s + 54073654905805927644889181482233600) * s + 154496155623223730965927629644672000000 := by
  unfold R15; ring

private lemma R15_lt_lead {x : ℤ} (hx : 20000 ≤ x) : R15 x < 2416500 * x ^ 9 := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 2416500 * x ^ 9 - R15 x := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, R15_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R15_gt_scaled_shift (s : ℤ) :
    15625000 * R15 (s + 20000) - 10077696 * 2416500 * (s + 20000) ^ 9 =
      (((((((((13405060116000) * s + 2412910820880000000) * s + 193032863784460546875000) * s + 9008200133920476562500000000) * s + 270245996096668615120978125000000) * s + 5404919710708155262097812500000000000) * s + 72065592622355147983912400457171875000000) * s + 617705043410150459678244027430312500000000000) * s + 3088525005825542096782380548606539340100000000000) * s + 6863388365389568387129203657380786802000000000000000 := by
  unfold R15; ring

private lemma R15_gt_scaled {x : ℤ} (hx : 20000 ≤ x) : 10077696 * 2416500 * x ^ 9 < 15625000 * R15 x := by
  have hs : 0 ≤ x - 20000 := by omega
  have hpos : 0 < 15625000 * R15 x - 10077696 * 2416500 * x ^ 9 := by
    have heq : x = (x - 20000) + 20000 := by omega
    rw [heq, R15_gt_scaled_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k15_scale8_id (p q r : ℤ) (h : 729 * p + r = q ^ 3) :
    729 * (8 * p) + 8 * r = (2 * q) ^ 3 := by
  have h1 : 8 * (729 * p + r) = (2 * q) ^ 3 := by rw [h]; ring
  linarith

private lemma k15_pow5_id (u v : ℤ) :
    (6 * u) ^ 5 = 7776 * u ^ 5 ∧ (5 * v) ^ 5 = 3125 * v ^ 5 := ⟨by ring, by ring⟩

private lemma k15_pow9_id (u v : ℤ) :
    (5 * v) ^ 9 = 1953125 * v ^ 9 ∧ (6 * u) ^ 9 = 10077696 * u ^ 9 := ⟨by ring, by ring⟩

private lemma k15_core {u v : ℤ} (hu : 20000 ≤ u) (huv : u < v)
    (heq : P15 v = 8 * P15 u) : False := by
  have hv : 20000 ≤ v := by omega
  have hQu : 1 ≤ Q15 u := by have := Q15_pos hu; omega
  have hQv : 1 ≤ Q15 v := by have := Q15_pos hv; omega
  have hRu : 0 < R15 u := R15_pos hu
  have hRv : 0 < R15 v := R15_pos hv
  have hid_u := P15_add_R15_eq_Q15_cube u
  have hid_v := P15_add_R15_eq_Q15_cube v
  have hid_8u := k15_scale8_id (P15 u) (Q15 u) (R15 u) hid_u
  have hrem_v := k15_rem1_lt hv
  have hrem_8u := k15_rem8_lt hu
  have hcb_v := cube_sub_one_id (Q15 v)
  have hcb_2u := cube_sub_one_id (2 * Q15 u)
  have hcb_2u_simp : 3 * (2 * Q15 u) ^ 2 - 3 * (2 * Q15 u) + 1 =
      12 * Q15 u ^ 2 - 6 * Q15 u + 1 := by ring
  have hQeq : 2 * Q15 u = Q15 v :=
    runge_cube_squeeze_eq (x := 729 * (8 * P15 u)) (by omega) hQv
      (by omega) (by omega) (by rw [← heq]; omega) (by rw [← heq]; omega)
  have hReq : 8 * R15 u = R15 v := by
    have hc : (2 * Q15 u) ^ 3 = Q15 v ^ 3 := congrArg (fun z => z ^ 3) hQeq
    omega
  have hlin : 5 * v < 6 * u := by
    by_contra hge
    have hle : (6 * u) ^ 5 ≤ (5 * v) ^ 5 := int_pow_le_pow_left (by omega) (by omega) 5
    obtain ⟨h6, h5⟩ := k15_pow5_id u v
    rw [h6, h5] at hle
    have hQu_lt : Q15 u < 9 * u ^ 5 := Q15_lt_lead hu
    have hQv_gt : 63000 * v ^ 5 < 7776 * Q15 v := Q15_gt_scaled hv
    have hu5 : 0 < u ^ 5 := int_pow_pos (by omega) 5
    omega
  have hpow9 : (5 * v) ^ 9 < (6 * u) ^ 9 := int_pow_lt_pow_left (by omega) hlin (by omega)
  obtain ⟨hp5v, hp6u⟩ := k15_pow9_id u v
  have hRv_lt : R15 v < 2416500 * v ^ 9 := R15_lt_lead hv
  have hRu_gt : 10077696 * 2416500 * u ^ 9 < 15625000 * R15 u := R15_gt_scaled hu
  have h1953v : 1953125 * R15 v < 10077696 * 2416500 * u ^ 9 := by
    have h1 : 1953125 * R15 v < 1953125 * (2416500 * v ^ 9) :=
      mul_lt_mul_of_pos_left hRv_lt (by norm_num)
    have h2 : 2416500 * (5 * v) ^ 9 < 2416500 * (6 * u) ^ 9 :=
      mul_lt_mul_of_pos_left hpow9 (by norm_num)
    rw [hp5v, hp6u] at h2
    omega
  omega

/-- Theorem 3 (`k = 15`, `R = 8/1`): Every collision `∏ Ioc m (m+15) = 8 * ∏ Ioc n (n+15)`
with `n < m` satisfies `n + 8 < 20000`. -/
private theorem k15_ratio_8_1_runge_bound {n m : ℕ} (hnm : n < m)
    (heq : ∏ i ∈ Finset.Ioc m (m + 15), i = 8 * ∏ i ∈ Finset.Ioc n (n + 15), i) :
    n + 8 < 20000 := by
  by_contra hge
  have hcast : ((∏ i ∈ Ioc m (m + 15), i : ℕ) : ℤ) =
      8 * ((∏ i ∈ Ioc n (n + 15), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 15, nat_cast_prod_Ioc n 15] at hcast
  have hm_eq := prod_Ioc_odd_centered 7 m
  have hn_eq := prod_Ioc_odd_centered 7 n
  rw [show (2 * 7 + 1 : ℕ) = 15 by norm_num] at hm_eq hn_eq
  have hPm : ∏ i ∈ Ioc m (m + 15), (i : ℤ) = P15 ((m : ℤ) + 8) := by
    rw [hm_eq, ← prod_range_7_odd_eq]
    have ht : (m : ℤ) + (7 : ℕ) + 1 = (m : ℤ) + 8 := by push_cast; ring
    rw [ht]
  have hPn : ∏ i ∈ Ioc n (n + 15), (i : ℤ) = P15 ((n : ℤ) + 8) := by
    rw [hn_eq, ← prod_range_7_odd_eq]
    have ht : (n : ℤ) + (7 : ℕ) + 1 = (n : ℤ) + 8 := by push_cast; ring
    rw [ht]
  rw [hPm, hPn] at hcast
  exact k15_core (by omega) (by omega) hcast


-- =============================================================================
-- SECTION 5: k = 20, ALL 4 SQUARE RATIOS -- UNCONDITIONAL BOUND 2 * n + 21 < 3112424
-- =============================================================================

/-- Centered `k = 20` polynomial `P20 S = ∏_{j=0}^9 (S - (2j+1)^2)` (`S = (2 * n + 21) ^ 2`). -/
private def P20 (S : ℤ) : ℤ :=
  (S - 1) * (S - 9) * (S - 25) * (S - 49) * (S - 81) *
  (S - 121) * (S - 169) * (S - 225) * (S - 289) * (S - 361)

/-- Degree-5 Runge square polynomial for `k = 20`. -/
private def Q20 (S : ℤ) : ℤ :=
  S ^ 5 - 665 * S ^ 4 + 141778 * S ^ 3 - 11228810 * S ^ 2 +
  260432221 * S - 5636490125

/-- Degree-4 Runge square remainder `R20 S = Q20 S ^ 2 - P20 S`. -/
private def R20 (S : ℤ) : ℤ :=
  3229057600000 * S ^ 4 - 1050408889600000 * S ^ 3 +
  98738651827200000 * S ^ 2 - 2417704523968000000 * S +
  31341350767572160000

private lemma prod_range_10_eq (S : ℤ) :
    ∏ j ∈ range 10, (S - (2 * (j : ℤ) + 1) ^ 2) = P20 S := by
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, P20]
  ring

/-- Exact Runge square identity for `k = 20`: `P20 S + R20 S = Q20 S ^ 2`. -/
private lemma P20_add_R20_eq_Q20_sq (S : ℤ) : P20 S + R20 S = Q20 S ^ 2 := by
  unfold P20 Q20 R20; ring


private lemma Q20_pos_shift (s : ℤ) :
    Q20 (s + 9687183155776) =
      (((((1) * s + 48435915778215) * s + 938415174909734715627399378) * s + 9090599675385361740210737660417571803894) * s + 44031152025043399987306923361495118610820160112448605) * s + 85307566844111318650601182033405786434510396331618715672246308275 := by
  unfold Q20; ring

private lemma Q20_pos {x : ℤ} (hx : 9687183155776 ≤ x) : 0 < Q20 x := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < Q20 x := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, Q20_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma R20_pos_shift (s : ℤ) :
    R20 (s + 9687183155776) =
      ((((3229057600000) * s + 125121889565951497900800000) * s + 1818117991517962042519321975764864000000) * s + 11741627988332157595572834993471277249695344448000000) * s + 28435825217251108063120364886721401657705055855526292737799360000 := by
  unfold R20; ring

private lemma R20_pos {x : ℤ} (hx : 9687183155776 ≤ x) : 0 < R20 x := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < R20 x := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, R20_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma k20_rem6_lt_shift (s : ℤ) :
    2 * Q20 (s + 9687183155776) - 6 * R20 (s + 9687183155776) - 1 =
      (((((2) * s + 77497485956430) * s + 1126099012423760443849998756) * s + 7272491401662951225305543466245959607788) * s + 17612536120093854401176836762162573723468253536897210) * s + 182384715988922480174746483162922790457530079674917696456549 := by
  unfold Q20 R20; ring

private lemma k20_rem6_lt {x : ℤ} (hx : 9687183155776 ≤ x) : 6 * R20 x < 2 * Q20 x - 1 := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < 2 * Q20 x - 6 * R20 x - 1 := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, k20_rem6_lt_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q20_lt_lead_shift (s : ℤ) :
    (s + 9687183155776) ^ 5 - Q20 (s + 9687183155776) =
      ((((665) * s + 25767907194222382) * s + 374427654795145258145459481866) * s + 2418099513712189991070180700158427712826275) * s + 5856143219523494729553608662376714630783341314365633101 := by
  unfold Q20; ring

private lemma Q20_lt_lead {x : ℤ} (hx : 9687183155776 ≤ x) : Q20 x < x ^ 5 := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < x ^ 5 - Q20 x := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, Q20_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q20_gt_99_100_shift (s : ℤ) :
    100 * Q20 (s + 9687183155776) - 99 * (s + 9687183155776) ^ 5 =
      (((((1) * s + 48435915712380) * s + 938415172358711903399383560) * s + 9090599638317023915491357104017083099160) * s + 44031151785651548129800114245547229295135816542647380) * s + 85307566264353139917775203807598528859215647884067925550048631276 := by
  unfold Q20; ring

private lemma Q20_gt_99_100 {x : ℤ} (hx : 9687183155776 ≤ x) : 99 * x ^ 5 < 100 * Q20 x := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < 100 * Q20 x - 99 * x ^ 5 := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, Q20_gt_99_100_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R20_lt_lead_shift (s : ℤ) :
    3229057600000 * (s + 9687183155776) ^ 4 - R20 (s + 9687183155776) =
      (((1050408889600000) * s + 30526509905932737307161600000) * s + 295715892564424319687177651233095462400000) * s + 954884671112030256551090189572978635367971932818240000 := by
  unfold R20; ring

private lemma R20_lt_lead {x : ℤ} (hx : 9687183155776 ≤ x) : R20 x < 3229057600000 * x ^ 4 := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < 3229057600000 * x ^ 4 - R20 x := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, R20_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R20_gt_99_100_shift (s : ℤ) :
    100 * R20 (s + 9687183155776) - 99 * 3229057600000 * (s + 9687183155776) ^ 4 =
      ((((3229057600000) * s + 125121889461961017830400000) * s + 1818117988495837561831980982355865600000) * s + 11741627959056284231694827344440689777618893670400000) * s + 28435825122717525623029369488163472889980170954097071388793600000 := by
  unfold R20; ring

private lemma R20_gt_99_100 {x : ℤ} (hx : 9687183155776 ≤ x) : 99 * 3229057600000 * x ^ 4 < 100 * R20 x := by
  have hs : 0 ≤ x - 9687183155776 := by omega
  have hpos : 0 < 100 * R20 x - 99 * 3229057600000 * x ^ 4 := by
    have heq : x = (x - 9687183155776) + 9687183155776 := by omega
    rw [heq, R20_gt_99_100_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k20_scale_id (C p q r : ℤ) (h : p + r = q ^ 2) :
    C ^ 2 * p + C ^ 2 * r = (C * q) ^ 2 := by
  have h1 : C ^ 2 * (p + r) = (C * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k20_sandwich {C x : ℤ} (hC1 : 1 ≤ C) (hC6 : C ≤ 6) (hx : 9687183155776 ≤ x) :
    (C * Q20 x - 1) ^ 2 < C ^ 2 * P20 x ∧ C ^ 2 * P20 x < (C * Q20 x) ^ 2 := by
  have hQ : 1 ≤ Q20 x := by have := Q20_pos hx; omega
  have hR : 0 < R20 x := R20_pos hx
  have hid := k20_scale_id C (P20 x) (Q20 x) (R20 x) (P20_add_R20_eq_Q20_sq x)
  have hC2R_pos : 0 < C ^ 2 * R20 x := mul_pos (int_pow_pos (by omega) 2) hR
  have hrem6 : 6 * R20 x < 2 * Q20 x - 1 := k20_rem6_lt hx
  have hC_rem : C * (6 * R20 x) < C * (2 * Q20 x - 1) :=
    mul_lt_mul_of_pos_left hrem6 (by omega)
  have hC2_le : C ^ 2 * R20 x ≤ C * (6 * R20 x) := by
    have h1 : C * R20 x ≤ 6 * R20 x := mul_le_mul_of_nonneg_right hC6 (le_of_lt hR)
    have h2 : C * (C * R20 x) ≤ C * (6 * R20 x) := mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : C * (C * R20 x) = C ^ 2 * R20 x := by ring
    omega
  have hsq := sq_sub_one_id (C * Q20 x)
  have hC_dist : C * (2 * Q20 x - 1) = 2 * (C * Q20 x) - C := by ring
  exact ⟨by omega, by omega⟩

private lemma k20_ratio_gap {A B : ℤ} (hB : 1 ≤ B) (hBA : B < A) (hA6 : A ≤ 6) :
    (100 : ℤ) ^ 9 * B ^ 6 < 99 ^ 9 * A ^ 6 := by
  have hA2 : 2 ≤ A := by omega
  interval_cases A <;> interval_cases B <;> norm_num

private lemma k20_pow_id1 (L v : ℤ) : (L * v ^ 4) ^ 5 = L ^ 5 * v ^ 20 := by ring
private lemma k20_pow_id2 (B q v : ℤ) :
    (99 * v ^ 5) ^ 4 * B ^ 4 = 99 ^ 4 * B ^ 4 * v ^ 20 ∧
    (100 * q) ^ 4 * B ^ 4 = 100 ^ 4 * (B * q) ^ 4 := ⟨by ring, by ring⟩
private lemma k20_pow_id3 (A u : ℤ) :
    100 ^ 4 * (A * u ^ 5) ^ 4 = 100 ^ 4 * A ^ 4 * u ^ 20 := by ring
private lemma k20_pow_id4 (L u r : ℤ) :
    (99 * L * u ^ 4) ^ 5 = 99 ^ 5 * L ^ 5 * u ^ 20 ∧
    (100 * r) ^ 5 = 100 ^ 5 * r ^ 5 := ⟨by ring, by ring⟩
private lemma k20_chain_id1 (B r : ℤ) :
    99 ^ 9 * (B ^ 2 * r) ^ 5 = (99 ^ 9 * B ^ 10) * r ^ 5 := by ring
private lemma k20_chain_id2 (B L v : ℤ) :
    (99 ^ 9 * B ^ 10) * (L ^ 5 * v ^ 20) =
      (99 ^ 5 * L ^ 5 * B ^ 6) * (99 ^ 4 * B ^ 4 * v ^ 20) := by ring
private lemma k20_chain_id3 (A B L u : ℤ) :
    (99 ^ 5 * L ^ 5 * B ^ 6) * (100 ^ 4 * A ^ 4 * u ^ 20) =
      (100 ^ 4 * A ^ 4 * B ^ 6) * (99 ^ 5 * L ^ 5 * u ^ 20) := by ring
private lemma k20_chain_id4 (A B r : ℤ) :
    (100 ^ 4 * A ^ 4 * B ^ 6) * (100 ^ 5 * r ^ 5) =
      (100 ^ 9 * B ^ 6) * (A ^ 4 * r ^ 5) := by ring
private lemma k20_chain_id5 (A r : ℤ) :
    (99 ^ 9 * A ^ 6) * (A ^ 4 * r ^ 5) = 99 ^ 9 * (A ^ 2 * r) ^ 5 := by ring

private lemma k20_core {A B u v : ℤ}
    (hB : 1 ≤ B) (hBA : B < A) (hA6 : A ≤ 6) (hu : 9687183155776 ≤ u) (huv : u < v)
    (heq : B ^ 2 * P20 v = A ^ 2 * P20 u) : False := by
  have hv : 9687183155776 ≤ v := by omega
  have hA : 1 ≤ A := by omega
  have hQu_pos : 0 < Q20 u := Q20_pos hu
  have hQv_pos : 0 < Q20 v := Q20_pos hv
  have hRu_pos : 0 < R20 u := R20_pos hu
  have hRv_pos : 0 < R20 v := R20_pos hv
  obtain ⟨hAlo, hAhi⟩ := k20_sandwich hA hA6 hu
  obtain ⟨hBlo, hBhi⟩ := k20_sandwich hB (by omega) hv
  rw [heq] at hBlo hBhi
  have hAQ1 : 1 ≤ A * Q20 u := by have := mul_pos (by omega : 0 < A) hQu_pos; omega
  have hBQ1 : 1 ≤ B * Q20 v := by have := mul_pos (by omega : 0 < B) hQv_pos; omega
  have hQeq : A * Q20 u = B * Q20 v :=
    runge_square_squeeze_eq hAQ1 hBQ1 hAlo hAhi hBlo hBhi
  have hReq : A ^ 2 * R20 u = B ^ 2 * R20 v := by
    have h1 := k20_scale_id A (P20 u) (Q20 u) (R20 u) (P20_add_R20_eq_Q20_sq u)
    have h2 := k20_scale_id B (P20 v) (Q20 v) (R20 v) (P20_add_R20_eq_Q20_sq v)
    have hsq : (A * Q20 u) ^ 2 = (B * Q20 v) ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hRv_pow : R20 v ^ 5 < 3229057600000 ^ 5 * v ^ 20 := by
    have h0 := int_pow_lt_pow_left (le_of_lt hRv_pos) (R20_lt_lead hv) (d := 5) (by omega)
    rw [k20_pow_id1] at h0; exact h0
  have hQv_pow : 99 ^ 4 * B ^ 4 * v ^ 20 < 100 ^ 4 * A ^ 4 * u ^ 20 := by
    have h1 := int_pow_lt_pow_left (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 5))
      (Q20_gt_99_100 hv) (d := 4) (by omega)
    have h2 : (99 * v ^ 5) ^ 4 * B ^ 4 < (100 * Q20 v) ^ 4 * B ^ 4 :=
      mul_lt_mul_of_pos_right h1 (int_pow_pos (by omega) 4)
    obtain ⟨hp1, hp2⟩ := k20_pow_id2 B (Q20 v) v
    rw [hp1, hp2, ← hQeq] at h2
    have h3 : A * Q20 u < A * u ^ 5 := mul_lt_mul_of_pos_left (Q20_lt_lead hu) (by omega)
    have h4 := int_pow_lt_pow_left (mul_nonneg (by omega) (le_of_lt hQu_pos)) h3 (d := 4) (by omega)
    have h5 : 100 ^ 4 * (A * Q20 u) ^ 4 < 100 ^ 4 * (A * u ^ 5) ^ 4 :=
      mul_lt_mul_of_pos_left h4 (by norm_num)
    rw [k20_pow_id3] at h5
    exact lt_trans h2 h5
  have hRu_pow : 99 ^ 5 * 3229057600000 ^ 5 * u ^ 20 < 100 ^ 5 * R20 u ^ 5 := by
    have h0 := int_pow_lt_pow_left
      (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 4))
      (R20_gt_99_100 hu) (d := 5) (by omega)
    obtain ⟨hp1, hp2⟩ := k20_pow_id4 3229057600000 u (R20 u)
    rw [hp1, hp2] at h0; exact h0
  have hAB := k20_ratio_gap hB hBA hA6
  have hchain : 99 ^ 9 * (B ^ 2 * R20 v) ^ 5 < 99 ^ 9 * (A ^ 2 * R20 u) ^ 5 := by
    calc
      99 ^ 9 * (B ^ 2 * R20 v) ^ 5
          = (99 ^ 9 * B ^ 10) * R20 v ^ 5 := k20_chain_id1 B (R20 v)
      _ < (99 ^ 9 * B ^ 10) * (3229057600000 ^ 5 * v ^ 20) :=
          mul_lt_mul_of_pos_left hRv_pow (mul_pos (by norm_num) (int_pow_pos (by omega) 10))
      _ = (99 ^ 5 * 3229057600000 ^ 5 * B ^ 6) * (99 ^ 4 * B ^ 4 * v ^ 20) :=
          k20_chain_id2 B 3229057600000 v
      _ < (99 ^ 5 * 3229057600000 ^ 5 * B ^ 6) * (100 ^ 4 * A ^ 4 * u ^ 20) :=
          mul_lt_mul_of_pos_left hQv_pow (mul_pos (by norm_num) (int_pow_pos (by omega) 6))
      _ = (100 ^ 4 * A ^ 4 * B ^ 6) * (99 ^ 5 * 3229057600000 ^ 5 * u ^ 20) :=
          k20_chain_id3 A B 3229057600000 u
      _ < (100 ^ 4 * A ^ 4 * B ^ 6) * (100 ^ 5 * R20 u ^ 5) :=
          mul_lt_mul_of_pos_left hRu_pow
            (mul_pos (mul_pos (by norm_num) (int_pow_pos (by omega) 4)) (int_pow_pos (by omega) 6))
      _ = (100 ^ 9 * B ^ 6) * (A ^ 4 * R20 u ^ 5) := k20_chain_id4 A B (R20 u)
      _ < (99 ^ 9 * A ^ 6) * (A ^ 4 * R20 u ^ 5) :=
          mul_lt_mul_of_pos_right hAB (mul_pos (int_pow_pos (by omega) 4) (int_pow_pos hRu_pos 5))
      _ = 99 ^ 9 * (A ^ 2 * R20 u) ^ 5 := k20_chain_id5 A (R20 u)
  rw [hReq] at hchain
  exact lt_irrefl _ hchain

/-- Theorem 4 (`k = 20`, all 4 square ratios `{4/1, 9/1, 9/4, 36/1}`):
For any `1 ≤ B < A ≤ 6` and `n < m`, `B ^ 2 * ∏ Ioc m (m+20) = A ^ 2 * ∏ Ioc n (n+20)`
implies `2 * n + 21 < 3112424`. -/
private theorem k20_square_ratio_runge_bound {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hA6 : A ≤ 6) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 20), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 20), i) :
    2 * n + 21 < 3112424 := by
  by_contra hge
  have hcast : ((B : ℤ) ^ 2) * ((∏ i ∈ Ioc m (m + 20), i : ℕ) : ℤ) =
      ((A : ℤ) ^ 2) * ((∏ i ∈ Ioc n (n + 20), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 20, nat_cast_prod_Ioc n 20] at hcast
  have hm_eq := prod_Ioc_even_centered 10 m
  have hn_eq := prod_Ioc_even_centered 10 n
  rw [show (2 * 10 : ℕ) = 20 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 20 * ∏ i ∈ Ioc m (m + 20), (i : ℤ) = P20 ((2 * (m : ℤ) + 21) ^ 2) := by
    rw [hm_eq, ← prod_range_10_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 20 * ∏ i ∈ Ioc n (n + 20), (i : ℤ) = P20 ((2 * (n : ℤ) + 21) ^ 2) := by
    rw [hn_eq, ← prod_range_10_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : (B : ℤ) ^ 2 * P20 ((2 * (m : ℤ) + 21) ^ 2) =
      (A : ℤ) ^ 2 * P20 ((2 * (n : ℤ) + 21) ^ 2) := by
    rw [← hPm, ← hPn]
    calc
      (B : ℤ) ^ 2 * ((2 : ℤ) ^ 20 * ∏ i ∈ Ioc m (m + 20), (i : ℤ))
          = (2 : ℤ) ^ 20 * ((B : ℤ) ^ 2 * ∏ i ∈ Ioc m (m + 20), (i : ℤ)) := by ring
      _ = (2 : ℤ) ^ 20 * ((A : ℤ) ^ 2 * ∏ i ∈ Ioc n (n + 20), (i : ℤ)) := by rw [hcast]
      _ = (A : ℤ) ^ 2 * ((2 : ℤ) ^ 20 * ∏ i ∈ Ioc n (n + 20), (i : ℤ)) := by ring
  have hu : (9687183155776 : ℤ) ≤ (2 * (n : ℤ) + 21) ^ 2 := by
    have h1 : (3112424 : ℤ) ^ 2 ≤ (2 * (n : ℤ) + 21) ^ 2 :=
      int_pow_le_pow_left (by norm_num) (by omega) 2
    have h2 : (3112424 : ℤ) ^ 2 = 9687183155776 := by norm_num
    omega
  have huv : (2 * (n : ℤ) + 21) ^ 2 < (2 * (m : ℤ) + 21) ^ 2 :=
    int_pow_lt_pow_left (by omega) (by omega) (by omega)
  exact k20_core (by omega) (by omega) (by omega) hu huv hPeq

/-- Specialization of `k20_square_ratio_runge_bound` to the 4 square ratios
`{(4,1), (9,1), (9,4), (36,1)}`. -/
private theorem k20_four_square_ratios_runge_bound {a b n m : ℕ}
    (hrat : isFourSquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 20), i = a * ∏ i ∈ Finset.Ioc n (n + 20), i) :
    2 * n + 21 < 3112424 := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact k20_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k20_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) (by omega) hnm heq
  · exact k20_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) (by omega) hnm heq
  · exact k20_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) (by omega) hnm heq


-- =============================================================================
-- SECTION 6: k = 14, ALL 4 SQUARE RATIOS -- UNCONDITIONAL BOUND 2 * n + 15 < 41214000 * A
-- =============================================================================

/-- Centered `k = 14` polynomial `P14 t = ∏_{j=0}^6 (t^2 - (2j+1)^2)` (`t = 2 * n + 15`). -/
private def P14 (t : ℤ) : ℤ :=
  (t ^ 2 - 1) * (t ^ 2 - 9) * (t ^ 2 - 25) * (t ^ 2 - 49) *
  (t ^ 2 - 81) * (t ^ 2 - 121) * (t ^ 2 - 169)

/-- Degree-7 Runge square polynomial for `k = 14`. -/
private def Q14 (t : ℤ) : ℤ :=
  16 * t ^ 7 - 3640 * t ^ 5 + 202566 * t ^ 3 - 2656355 * t

/-- Degree-6 Runge square remainder `R14 t = Q14 t ^ 2 - 256 * P14 t`. -/
private def R14 (t : ℤ) : ℤ :=
  1318847348 * t ^ 6 - 92807039780 * t ^ 4 + 1455430979401 * t ^ 2 + 4674935865600

private lemma prod_range_7_even_eq (t : ℤ) :
    ∏ j ∈ range 7, (t ^ 2 - (2 * (j : ℤ) + 1) ^ 2) = P14 t := by
  simp only [prod_range_succ, prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, P14]
  ring

/-- Exact Runge square identity for `k = 14`: `256 * P14 t + R14 t = Q14 t ^ 2`. -/
private lemma P14_add_R14_eq_Q14_sq (t : ℤ) : 256 * P14 t + R14 t = Q14 t ^ 2 := by
  unfold P14 Q14 R14; ring


private lemma Q14_pos_shift (s : ℤ) :
    Q14 (s + 41214000) =
      (((((((16) * s + 4615968000) * s + 570727515455996360) * s + 39203273036671889905200000) * s + 1615723694933364356145825600202566) * s + 39954261817789187859417480303445665372000) * s + 548891648852770359139315566313220852641605343645) * s + 3231717202259601700842147569401152819830301224985030000 := by
  unfold Q14; ring

private lemma Q14_pos {x : ℤ} (hx : 41214000 ≤ x) : 0 < Q14 x := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < Q14 x := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, Q14_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma R14_pos_shift (s : ℤ) :
    R14 (s + 41214000) =
      ((((((1318847348) * s + 326129847602832000) * s + 33602788847757702312960220) * s + 1846540452761971057636890028320000) * s + 57077488665098433452699102922226150979401) * s + 940956647137336339271472843576056567490065628000) * s + 6463431209186274058185967693298009395192267071131865600 := by
  unfold R14; ring

private lemma R14_pos {x : ℤ} (hx : 41214000 ≤ x) : 0 < R14 x := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < R14 x := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, R14_pos_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma Q14_lt_lead_shift (s : ℤ) :
    16 * (s + 41214000) ^ 7 - Q14 (s + 41214000) =
      (((((3640) * s + 750094800000) * s + 61828814174399797434) * s + 2548212747383696554334628000) * s + 52511020085335318779147358394656355) * s + 432837836359396293311180169698775014970000 := by
  unfold Q14; ring

private lemma Q14_lt_lead {x : ℤ} (hx : 41214000 ≤ x) : Q14 x < 16 * x ^ 7 := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < 16 * x ^ 7 - Q14 x := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, Q14_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R14_lt_lead_shift (s : ℤ) :
    1318847348 * (s + 41214000) ^ 6 - R14 (s + 41214000) =
      ((((92807039780) * s + 15299797349971680000) * s + 945848771972597773849020599) * s + 25988140858719016455432509934372000) * s + 267768809337810149955532807732928868134400 := by
  unfold R14; ring

private lemma R14_lt_lead {x : ℤ} (hx : 41214000 ≤ x) : R14 x < 1318847348 * x ^ 6 := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < 1318847348 * x ^ 6 - R14 x := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, R14_lt_lead_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma Q14_tail_pos_shift (s : ℤ) :
    202566 * (s + 41214000) ^ 3 - 2656355 * (s + 41214000) =
      (((202566) * s + 25045665372000) * s + 1032232052641605343645) * s + 14180803939190301224985030000 := by
  ring

private lemma Q14_tail_pos {x : ℤ} (hx : 41214000 ≤ x) : 2656355 * x < 202566 * x ^ 3 := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < 202566 * x ^ 3 - 2656355 * x := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, Q14_tail_pos_shift]
    exact horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma R14_tail_pos_shift (s : ℤ) :
    1455430979401 * (s + 41214000) ^ 2 + 4674935865600 =
      ((1455430979401) * s + 119968264770065628000) * s + 2472186032116747071131865600 := by
  ring

private lemma R14_tail_pos {x : ℤ} (hx : 41214000 ≤ x) : 0 < 1455430979401 * x ^ 2 + 4674935865600 := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < 1455430979401 * x ^ 2 + 4674935865600 := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, R14_tail_pos_shift]
    exact horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)
  exact hpos

private lemma k14_sand_gap_shift (s : ℤ) :
    652 * (s + 41214000) ^ 6 - 7280 * (s + 41214000) ^ 5 - 1 =
      ((((((652) * s + 161229160720) * s + 16612245824690400000) * s + 912876091339177411200000000) * s + 28217455147233269677036800000000000) * s + 465181657570820756453217465600000000000000) * s + 3195332661574688989606992732833279999999999999999 := by
  ring

private lemma k14_sand_gap {x : ℤ} (hx : 41214000 ≤ x) : 7280 * x ^ 5 + 1 < 652 * x ^ 6 := by
  have hs : 0 ≤ x - 41214000 := by omega
  have hpos : 0 < 652 * x ^ 6 - 7280 * x ^ 5 - 1 := by
    have heq : x = (x - 41214000) + 41214000 := by omega
    rw [heq, k14_sand_gap_shift]
    exact horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (horner_pos (by norm_num) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)) hs (by norm_num)
  omega

private lemma k14_scale_id (C p q r : ℤ) (h : 256 * p + r = q ^ 2) :
    256 * (C ^ 2 * p) + C ^ 2 * r = (C * q) ^ 2 := by
  have h1 : C ^ 2 * (256 * p + r) = (C * q) ^ 2 := by rw [h]; ring
  linarith

private lemma k14_Q_scaled_id (A x : ℤ) :
    10 * A * Q14 x - (10 * A - 1) * (16 * x ^ 7) =
      16 * x ^ 7 - 36400 * A * x ^ 5 + 10 * A * (202566 * x ^ 3 - 2656355 * x) := by
  unfold Q14; ring

private lemma k14_R_scaled_id (A x : ℤ) :
    10 * A * R14 x - (10 * A - 1) * (1318847348 * x ^ 6) =
      1318847348 * x ^ 6 - 928070397800 * A * x ^ 4 +
        10 * A * (1455430979401 * x ^ 2 + 4674935865600) := by
  unfold R14; ring

private lemma k14_Q_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 41214000 * A ≤ x) :
    (10 * A - 1) * (16 * x ^ 7) < 10 * A * Q14 x := by
  have hx0 : 41214000 ≤ x := by
    have h1 : 41214000 * 1 ≤ 41214000 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail : 2656355 * x < 202566 * x ^ 3 := Q14_tail_pos hx0
  have hdom : 36400 * A < 16 * x ^ 2 := by
    have hx2 : 41214000 * (41214000 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdom5 : 36400 * A * x ^ 5 < 16 * x ^ 7 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 5)
    have h2 : (16 * x ^ 2) * x ^ 5 = 16 * x ^ 7 := by ring
    have h3 : (36400 * A) * x ^ 5 = 36400 * A * x ^ 5 := by ring
    omega
  have hAtail : 0 < 10 * A * (202566 * x ^ 3 - 2656355 * x) :=
    mul_pos (by omega) (by omega)
  have hid := k14_Q_scaled_id A x
  omega

private lemma k14_R_lower_scaled {A x : ℤ} (hA : 1 ≤ A) (hx : 41214000 * A ≤ x) :
    (10 * A - 1) * (1318847348 * x ^ 6) < 10 * A * R14 x := by
  have hx0 : 41214000 ≤ x := by
    have h1 : 41214000 * 1 ≤ 41214000 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have htail := R14_tail_pos hx0
  have hdom : 928070397800 * A < 1318847348 * x ^ 2 := by
    have hx2 : 41214000 * (41214000 * A) ≤ x * x := mul_le_mul hx0 hx (by omega) (by omega)
    rw [← sq] at hx2; omega
  have hdom4 : 928070397800 * A * x ^ 4 < 1318847348 * x ^ 6 := by
    have h1 := mul_lt_mul_of_pos_right hdom (int_pow_pos (by omega : 0 < x) 4)
    have h2 : (1318847348 * x ^ 2) * x ^ 4 = 1318847348 * x ^ 6 := by ring
    have h3 : (928070397800 * A) * x ^ 4 = 928070397800 * A * x ^ 4 := by ring
    omega
  have hAtail : 0 < 10 * A * (1455430979401 * x ^ 2 + 4674935865600) :=
    mul_pos (by omega) htail
  have hid := k14_R_scaled_id A x
  omega

private lemma k14_sand_id (C x : ℤ) :
    2 * (C * Q14 x) - 1 =
      32 * C * x ^ 7 - 7280 * C * x ^ 5 + 2 * C * (202566 * x ^ 3 - 2656355 * x) - 1 := by
  unfold Q14; ring

private lemma k14_sandwich {C x : ℤ} (hC : 1 ≤ C) (hx : 41214000 * C ≤ x) :
    (C * Q14 x - 1) ^ 2 < 256 * (C ^ 2 * P14 x) ∧
      256 * (C ^ 2 * P14 x) < (C * Q14 x) ^ 2 := by
  have hx0 : 41214000 ≤ x := by
    have h1 : 41214000 * 1 ≤ 41214000 * C := mul_le_mul_of_nonneg_left hC (by norm_num)
    omega
  have hQ : 1 ≤ Q14 x := by have := Q14_pos hx0; omega
  have hR : 0 < R14 x := R14_pos hx0
  have hid := k14_scale_id C (P14 x) (Q14 x) (R14 x) (P14_add_R14_eq_Q14_sq x)
  have hC2R_pos : 0 < C ^ 2 * R14 x := mul_pos (int_pow_pos (by omega) 2) hR
  have hRlt : C ^ 2 * R14 x < 1318847348 * C ^ 2 * x ^ 6 := by
    have h1 := mul_lt_mul_of_pos_left (R14_lt_lead hx0) (int_pow_pos (by omega : 0 < C) 2)
    have h2 : C ^ 2 * (1318847348 * x ^ 6) = 1318847348 * C ^ 2 * x ^ 6 := by ring
    omega
  have hstep1 : 1318848000 * C ^ 2 * x ^ 6 ≤ 32 * C * x ^ 7 := by
    have h1 : (32 * C * x ^ 6) * (41214000 * C) ≤ (32 * C * x ^ 6) * x :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by omega) (int_pow_nonneg (by omega) 6))
    have h2 : (32 * C * x ^ 6) * (41214000 * C) = 1318848000 * C ^ 2 * x ^ 6 := by ring
    have h3 : (32 * C * x ^ 6) * x = 32 * C * x ^ 7 := by ring
    omega
  have hgap0 : 7280 * x ^ 5 + 1 < 652 * x ^ 6 := k14_sand_gap hx0
  have hgapC : 7280 * C * x ^ 5 + 1 < 652 * C ^ 2 * x ^ 6 := by
    have h1 : C * (7280 * x ^ 5 + 1) < C * (652 * x ^ 6) :=
      mul_lt_mul_of_pos_left hgap0 (by omega)
    have hpos : 0 < C * (652 * x ^ 6) :=
      mul_pos (by omega) (mul_pos (by norm_num) (int_pow_pos (by omega) 6))
    have h2 : 1 * (C * (652 * x ^ 6)) ≤ C * (C * (652 * x ^ 6)) :=
      mul_le_mul_of_nonneg_right hC (le_of_lt hpos)
    have h3 : C * (C * (652 * x ^ 6)) = 652 * C ^ 2 * x ^ 6 := by ring
    have h4 : C * (7280 * x ^ 5 + 1) = 7280 * C * x ^ 5 + C := by ring
    omega
  have htail : 0 < 2 * C * (202566 * x ^ 3 - 2656355 * x) :=
    mul_pos (by omega) (by have := Q14_tail_pos hx0; omega)
  have hsand := k14_sand_id C x
  have hsq := sq_sub_one_id (C * Q14 x)
  exact ⟨by linarith, by linarith⟩

private lemma k14_ratio_g1 (A : ℤ) :
    (10 * A - 1) ^ 2 * A - (10 * A) ^ 2 * (A - 1) = 80 * A ^ 2 + A := by ring

private lemma k14_ratio_g2 (A : ℤ) :
    (10 * A - 1) * A ^ 2 - (10 * A) * (A - 1) ^ 2 = 19 * A ^ 2 - 10 * A := by ring

private lemma k14_ratio_pow_id1 (A : ℤ) :
    ((10 * A) ^ 2 * (A - 1)) ^ 6 * ((10 * A) * (A - 1) ^ 2) =
      (10 * A) ^ 13 * (A - 1) ^ 8 := by ring

private lemma k14_ratio_pow_id2 (A : ℤ) :
    ((10 * A - 1) ^ 2 * A) ^ 6 * ((10 * A - 1) * A ^ 2) =
      (10 * A - 1) ^ 13 * A ^ 8 := by ring

private lemma k14_ratio_gap {A B : ℤ} (hB : 1 ≤ B) (hBA : B < A) :
    (10 * A) ^ 13 * B ^ 8 < (10 * A - 1) ^ 13 * A ^ 8 := by
  have hA2 : 2 ≤ A := by omega
  have hBpow : B ^ 8 ≤ (A - 1) ^ 8 := int_pow_le_pow_left (by omega) (by omega) 8
  have h1 : (10 * A) ^ 2 * (A - 1) < (10 * A - 1) ^ 2 * A := by
    have := k14_ratio_g1 A; nlinarith
  have h2 : (10 * A) * (A - 1) ^ 2 < (10 * A - 1) * A ^ 2 := by
    have := k14_ratio_g2 A; nlinarith
  have h1p := int_pow_lt_pow_left (mul_nonneg (int_pow_nonneg (by omega) 2) (by omega)) h1 (d := 6) (by omega)
  have hmul1 : ((10 * A) ^ 2 * (A - 1)) ^ 6 * ((10 * A) * (A - 1) ^ 2) <
      ((10 * A - 1) ^ 2 * A) ^ 6 * ((10 * A) * (A - 1) ^ 2) :=
    mul_lt_mul_of_pos_right h1p (mul_pos (by omega) (int_pow_pos (by omega) 2))
  have hmul2 : ((10 * A - 1) ^ 2 * A) ^ 6 * ((10 * A) * (A - 1) ^ 2) <
      ((10 * A - 1) ^ 2 * A) ^ 6 * ((10 * A - 1) * A ^ 2) :=
    mul_lt_mul_of_pos_left h2 (int_pow_pos (mul_pos (int_pow_pos (by omega) 2) (by omega)) 6)
  have hlt := lt_trans hmul1 hmul2
  rw [k14_ratio_pow_id1, k14_ratio_pow_id2] at hlt
  have hBle : (10 * A) ^ 13 * B ^ 8 ≤ (10 * A) ^ 13 * (A - 1) ^ 8 :=
    mul_le_mul_of_nonneg_left hBpow (int_pow_nonneg (by omega) 13)
  exact lt_of_le_of_lt hBle hlt

private lemma k14_pow_id1 (L v : ℤ) : (L * v ^ 6) ^ 7 = L ^ 7 * v ^ 42 := by ring
private lemma k14_pow_id2 (A B q v : ℤ) :
    ((10 * A - 1) * (16 * v ^ 7)) ^ 6 * B ^ 6 = (10 * A - 1) ^ 6 * 16 ^ 6 * B ^ 6 * v ^ 42 ∧
    (10 * A * q) ^ 6 * B ^ 6 = (10 * A) ^ 6 * (B * q) ^ 6 := ⟨by ring, by ring⟩
private lemma k14_pow_id3 (A u : ℤ) :
    (10 * A) ^ 6 * (A * (16 * u ^ 7)) ^ 6 = (10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * u ^ 42 := by ring
private lemma k14_pow_id4 (A L u r : ℤ) :
    ((10 * A - 1) * (L * u ^ 6)) ^ 7 = (10 * A - 1) ^ 7 * L ^ 7 * u ^ 42 ∧
    (10 * A * r) ^ 7 = (10 * A) ^ 7 * r ^ 7 := ⟨by ring, by ring⟩
private lemma k14_chain_id1 (A B r : ℤ) :
    (10 * A - 1) ^ 13 * (16 ^ 6 * (B ^ 2 * r) ^ 7) =
      ((10 * A - 1) ^ 13 * 16 ^ 6 * B ^ 14) * r ^ 7 := by ring
private lemma k14_chain_id2 (A B L v : ℤ) :
    ((10 * A - 1) ^ 13 * 16 ^ 6 * B ^ 14) * (L ^ 7 * v ^ 42) =
      ((10 * A - 1) ^ 7 * L ^ 7 * B ^ 8) * ((10 * A - 1) ^ 6 * 16 ^ 6 * B ^ 6 * v ^ 42) := by ring
private lemma k14_chain_id3 (A B L u : ℤ) :
    ((10 * A - 1) ^ 7 * L ^ 7 * B ^ 8) * ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * u ^ 42) =
      ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * B ^ 8) * ((10 * A - 1) ^ 7 * L ^ 7 * u ^ 42) := by ring
private lemma k14_chain_id4 (A B r : ℤ) :
    ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * B ^ 8) * ((10 * A) ^ 7 * r ^ 7) =
      ((10 * A) ^ 13 * B ^ 8) * (A ^ 6 * 16 ^ 6 * r ^ 7) := by ring
private lemma k14_chain_id5 (A r : ℤ) :
    ((10 * A - 1) ^ 13 * A ^ 8) * (A ^ 6 * 16 ^ 6 * r ^ 7) =
      (10 * A - 1) ^ 13 * (16 ^ 6 * (A ^ 2 * r) ^ 7) := by ring

private lemma k14_core {A B u v : ℤ}
    (hB : 1 ≤ B) (hBA : B < A) (hu : 41214000 * A ≤ u) (huv : u < v)
    (heq : B ^ 2 * P14 v = A ^ 2 * P14 u) : False := by
  have hA : 1 ≤ A := by omega
  have hu0 : 41214000 ≤ u := by
    have h1 : 41214000 * 1 ≤ 41214000 * A := mul_le_mul_of_nonneg_left hA (by norm_num)
    omega
  have hvA : 41214000 * A ≤ v := by omega
  have hvB : 41214000 * B ≤ v := by
    have h1 : 41214000 * B ≤ 41214000 * A := mul_le_mul_of_nonneg_left (le_of_lt hBA) (by norm_num)
    omega
  have hv0 : 41214000 ≤ v := by omega
  have hQu_pos : 0 < Q14 u := Q14_pos hu0
  have hQv_pos : 0 < Q14 v := Q14_pos hv0
  have hRu_pos : 0 < R14 u := R14_pos hu0
  have hRv_pos : 0 < R14 v := R14_pos hv0
  obtain ⟨hAlo, hAhi⟩ := k14_sandwich hA hu
  obtain ⟨hBlo, hBhi⟩ := k14_sandwich hB hvB
  have h256 : 256 * (B ^ 2 * P14 v) = 256 * (A ^ 2 * P14 u) :=
    congrArg (fun z => 256 * z) heq
  rw [h256] at hBlo hBhi
  have hAQ1 : 1 ≤ A * Q14 u := by have := mul_pos (by omega : 0 < A) hQu_pos; omega
  have hBQ1 : 1 ≤ B * Q14 v := by have := mul_pos (by omega : 0 < B) hQv_pos; omega
  have hQeq : A * Q14 u = B * Q14 v :=
    runge_square_squeeze_eq hAQ1 hBQ1 hAlo hAhi hBlo hBhi
  have hReq : A ^ 2 * R14 u = B ^ 2 * R14 v := by
    have h1 := k14_scale_id A (P14 u) (Q14 u) (R14 u) (P14_add_R14_eq_Q14_sq u)
    have h2 := k14_scale_id B (P14 v) (Q14 v) (R14 v) (P14_add_R14_eq_Q14_sq v)
    have hsq : (A * Q14 u) ^ 2 = (B * Q14 v) ^ 2 := congrArg (fun z => z ^ 2) hQeq
    omega
  have hRv_pow : R14 v ^ 7 < 1318847348 ^ 7 * v ^ 42 := by
    have h0 := int_pow_lt_pow_left (le_of_lt hRv_pos) (R14_lt_lead hv0) (d := 7) (by omega)
    rw [k14_pow_id1] at h0; exact h0
  have hQv_pow : (10 * A - 1) ^ 6 * 16 ^ 6 * B ^ 6 * v ^ 42 <
      (10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * u ^ 42 := by
    have h1 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 7)))
      (k14_Q_lower_scaled hA hvA) (d := 6) (by omega)
    have h2 : ((10 * A - 1) * (16 * v ^ 7)) ^ 6 * B ^ 6 < (10 * A * Q14 v) ^ 6 * B ^ 6 :=
      mul_lt_mul_of_pos_right h1 (int_pow_pos (by omega) 6)
    obtain ⟨hp1, hp2⟩ := k14_pow_id2 A B (Q14 v) v
    rw [hp1, hp2, ← hQeq] at h2
    have h3 : A * Q14 u < A * (16 * u ^ 7) := mul_lt_mul_of_pos_left (Q14_lt_lead hu0) (by omega)
    have h4 := int_pow_lt_pow_left (mul_nonneg (by omega) (le_of_lt hQu_pos)) h3 (d := 6) (by omega)
    have h5 : (10 * A) ^ 6 * (A * Q14 u) ^ 6 < (10 * A) ^ 6 * (A * (16 * u ^ 7)) ^ 6 :=
      mul_lt_mul_of_pos_left h4 (int_pow_pos (by omega) 6)
    rw [k14_pow_id3] at h5
    exact lt_trans h2 h5
  have hRu_pow : (10 * A - 1) ^ 7 * 1318847348 ^ 7 * u ^ 42 < (10 * A) ^ 7 * R14 u ^ 7 := by
    have h0 := int_pow_lt_pow_left
      (mul_nonneg (by omega) (mul_nonneg (by norm_num) (int_pow_nonneg (by omega) 6)))
      (k14_R_lower_scaled hA hu) (d := 7) (by omega)
    obtain ⟨hp1, hp2⟩ := k14_pow_id4 A 1318847348 u (R14 u)
    rw [hp1, hp2] at h0; exact h0
  have hAB := k14_ratio_gap hB hBA
  have hchain : (10 * A - 1) ^ 13 * (16 ^ 6 * (B ^ 2 * R14 v) ^ 7) <
      (10 * A - 1) ^ 13 * (16 ^ 6 * (A ^ 2 * R14 u) ^ 7) := by
    calc
      (10 * A - 1) ^ 13 * (16 ^ 6 * (B ^ 2 * R14 v) ^ 7)
          = ((10 * A - 1) ^ 13 * 16 ^ 6 * B ^ 14) * R14 v ^ 7 := k14_chain_id1 A B (R14 v)
      _ < ((10 * A - 1) ^ 13 * 16 ^ 6 * B ^ 14) * (1318847348 ^ 7 * v ^ 42) :=
          mul_lt_mul_of_pos_left hRv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 13) (by norm_num)) (int_pow_pos (by omega) 14))
      _ = ((10 * A - 1) ^ 7 * 1318847348 ^ 7 * B ^ 8) *
            ((10 * A - 1) ^ 6 * 16 ^ 6 * B ^ 6 * v ^ 42) := k14_chain_id2 A B 1318847348 v
      _ < ((10 * A - 1) ^ 7 * 1318847348 ^ 7 * B ^ 8) *
            ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * u ^ 42) :=
          mul_lt_mul_of_pos_left hQv_pow
            (mul_pos (mul_pos (int_pow_pos (by omega) 7) (by norm_num)) (int_pow_pos (by omega) 8))
      _ = ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * B ^ 8) *
            ((10 * A - 1) ^ 7 * 1318847348 ^ 7 * u ^ 42) := k14_chain_id3 A B 1318847348 u
      _ < ((10 * A) ^ 6 * A ^ 6 * 16 ^ 6 * B ^ 8) * ((10 * A) ^ 7 * R14 u ^ 7) :=
          mul_lt_mul_of_pos_left hRu_pow
            (mul_pos (mul_pos (mul_pos (int_pow_pos (by omega) 6) (int_pow_pos (by omega) 6))
              (by norm_num)) (int_pow_pos (by omega) 8))
      _ = ((10 * A) ^ 13 * B ^ 8) * (A ^ 6 * 16 ^ 6 * R14 u ^ 7) := k14_chain_id4 A B (R14 u)
      _ < ((10 * A - 1) ^ 13 * A ^ 8) * (A ^ 6 * 16 ^ 6 * R14 u ^ 7) :=
          mul_lt_mul_of_pos_right hAB
            (mul_pos (mul_pos (int_pow_pos (by omega) 6) (by norm_num)) (int_pow_pos hRu_pos 7))
      _ = (10 * A - 1) ^ 13 * (16 ^ 6 * (A ^ 2 * R14 u) ^ 7) := k14_chain_id5 A (R14 u)
  rw [hReq] at hchain
  exact lt_irrefl _ hchain

/-- Theorem 5 (`k = 14`, all square ratios including `{4/1, 9/1, 9/4, 36/1}`):
For any `1 ≤ B < A` and `n < m`, `B ^ 2 * ∏ Ioc m (m+14) = A ^ 2 * ∏ Ioc n (n+14)`
implies `2 * n + 15 < 41214000 * A`. -/
private theorem k14_square_ratio_runge_bound {A B n m : ℕ}
    (hB : 1 ≤ B) (hBA : B < A) (hnm : n < m)
    (heq : B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 14), i =
      A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 14), i) :
    2 * n + 15 < 41214000 * A := by
  by_contra hge
  have hcast : ((B : ℤ) ^ 2) * ((∏ i ∈ Ioc m (m + 14), i : ℕ) : ℤ) =
      ((A : ℤ) ^ 2) * ((∏ i ∈ Ioc n (n + 14), i : ℕ) : ℤ) := by exact_mod_cast heq
  rw [nat_cast_prod_Ioc m 14, nat_cast_prod_Ioc n 14] at hcast
  have hm_eq := prod_Ioc_even_centered 7 m
  have hn_eq := prod_Ioc_even_centered 7 n
  rw [show (2 * 7 : ℕ) = 14 by norm_num] at hm_eq hn_eq
  have hPm : (2 : ℤ) ^ 14 * ∏ i ∈ Ioc m (m + 14), (i : ℤ) = P14 (2 * (m : ℤ) + 15) := by
    rw [hm_eq, ← prod_range_7_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPn : (2 : ℤ) ^ 14 * ∏ i ∈ Ioc n (n + 14), (i : ℤ) = P14 (2 * (n : ℤ) + 15) := by
    rw [hn_eq, ← prod_range_7_even_eq]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hPeq : (B : ℤ) ^ 2 * P14 (2 * (m : ℤ) + 15) =
      (A : ℤ) ^ 2 * P14 (2 * (n : ℤ) + 15) := by
    rw [← hPm, ← hPn]
    calc
      (B : ℤ) ^ 2 * ((2 : ℤ) ^ 14 * ∏ i ∈ Ioc m (m + 14), (i : ℤ))
          = (2 : ℤ) ^ 14 * ((B : ℤ) ^ 2 * ∏ i ∈ Ioc m (m + 14), (i : ℤ)) := by ring
      _ = (2 : ℤ) ^ 14 * ((A : ℤ) ^ 2 * ∏ i ∈ Ioc n (n + 14), (i : ℤ)) := by rw [hcast]
      _ = (A : ℤ) ^ 2 * ((2 : ℤ) ^ 14 * ∏ i ∈ Ioc n (n + 14), (i : ℤ)) := by ring
  have hu : (41214000 : ℤ) * (A : ℤ) ≤ 2 * (n : ℤ) + 15 := by
    have : 41214000 * A ≤ 2 * n + 15 := by omega
    exact_mod_cast this
  exact k14_core (by omega) (by omega) hu (by omega) hPeq

/-- Specialization of `k14_square_ratio_runge_bound` to the 4 square ratios
`{(4,1), (9,1), (9,4), (36,1)}`. -/
private theorem k14_four_square_ratios_runge_bounds {a b n m : ℕ}
    (hrat : isFourSquareRatio a b) (hnm : n < m)
    (heq : b * ∏ i ∈ Finset.Ioc m (m + 14), i = a * ∏ i ∈ Finset.Ioc n (n + 14), i) :
    (a = 4 ∧ b = 1 ∧ 2 * n + 15 < 41214000 * 2) ∨
    (a = 9 ∧ b = 1 ∧ 2 * n + 15 < 41214000 * 3) ∨
    (a = 9 ∧ b = 4 ∧ 2 * n + 15 < 41214000 * 3) ∨
    (a = 36 ∧ b = 1 ∧ 2 * n + 15 < 41214000 * 6) := by
  rcases hrat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    exact ⟨rfl, rfl, k14_square_ratio_runge_bound (A := 2) (B := 1) (by omega) (by omega) hnm heq⟩
  · right; left
    exact ⟨rfl, rfl, k14_square_ratio_runge_bound (A := 3) (B := 1) (by omega) (by omega) hnm heq⟩
  · right; right; left
    exact ⟨rfl, rfl, k14_square_ratio_runge_bound (A := 3) (B := 2) (by omega) (by omega) hnm heq⟩
  · right; right; right
    exact ⟨rfl, rfl, k14_square_ratio_runge_bound (A := 6) (B := 1) (by omega) (by omega) hnm heq⟩

end Erdos677RungeBulkK14ToK20


def H1 : Prop :=
  ∀ k m n : ℕ, 12 ≤ k → k ≤ 13 → 10000 ≤ m → 1651 ≤ n → n + k + 1 ≤ m → m + 1 < 6 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ m n : ℕ, 10000 ≤ m → 1651 ≤ n → n + 15 ≤ m → m + 1 < 6 * (n + 14) →
    (∀ A B : ℕ, 1 ≤ B → B < A →
      B ^ 2 * ∏ i ∈ Finset.Ioc m (m + 14), i = A ^ 2 * ∏ i ∈ Finset.Ioc n (n + 14), i →
      2 * n + 15 < 41214000 * A) →
    Finset.lcmInterval m 14 ≠ Finset.lcmInterval n 14

def H3 : Prop :=
  ∀ m n : ℕ, 10000 ≤ m → 1651 ≤ n → n + 16 ≤ m → m + 1 < 6 * (n + 15) →
    (∏ i ∈ Finset.Ioc m (m + 15), i = 8 * ∏ i ∈ Finset.Ioc n (n + 15), i → n + 8 < 20000) →
    Finset.lcmInterval m 15 ≠ Finset.lcmInterval n 15

def H4 : Prop :=
  ∀ m n : ℕ, 10000 ≤ m → 1651 ≤ n → n + 17 ≤ m → m + 1 < 6 * (n + 16) →
    (∏ i ∈ Finset.Ioc m (m + 16), i = 9 * ∏ i ∈ Finset.Ioc n (n + 16), i → 2 * n + 17 < 56646) →
    Finset.lcmInterval m 16 ≠ Finset.lcmInterval n 16

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 k m n hk12 hk16 hm hn hmn hrat
  have hcases : (12 ≤ k ∧ k ≤ 13) ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases hcases with ⟨h12, h13⟩ | rfl | rfl | rfl
  · exact h1 k m n h12 h13 hm hn hmn hrat
  · exact h2 m n hm hn hmn hrat
      (fun A B hB hBA heq => Erdos677RungeBulkK14ToK20.k14_square_ratio_runge_bound hB hBA (by omega) heq)
  · exact h3 m n hm hn hmn hrat
      (fun heq => Erdos677RungeBulkK14ToK20.k15_ratio_8_1_runge_bound (by omega) heq)
  · exact h4 m n hm hn hmn hrat
      (fun heq => Erdos677RungeBulkK14ToK20.k16_ratio_9_1_runge_bound (by omega) heq)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
