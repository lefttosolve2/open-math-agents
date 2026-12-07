import OMAStatements.S_oeis_a267260
import Mathlib

open OMA.S_oeis_a267260 PowerSeries

private theorem rule : ∀ l c r : Bool,
    ruleOut 111 l c r = (!l || (c && !r) || (!c && r)) := by decide

/-- Even rows are ON at `t - 6` and on `t - 4 .. t` (nonnegative positions only); odd rows are
OFF on `t - 4 .. t - 2` and at `t` (positive positions only). -/
private theorem pat (t : ℕ) : ∀ i : ℤ, cell 111 t i =
    decide ((t % 2 = 0 ∧ 0 ≤ i ∧ (i = (t : ℤ) - 6 ∨ ((t : ℤ) - 4 ≤ i ∧ i ≤ (t : ℤ)))) ∨
      (t % 2 = 1 ∧ ¬ (1 ≤ i ∧ (((t : ℤ) - 4 ≤ i ∧ i ≤ (t : ℤ) - 2) ∨ i = (t : ℤ))))) := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = _
    rw [Bool.eq_iff_iff]
    push_cast
    simp only [decide_eq_true_eq, true_and, false_and, or_false]
    omega
  | succ t ih =>
    intro i
    show ruleOut 111 (cell 111 t (i - 1)) (cell 111 t i) (cell 111 t (i + 1)) = _
    rw [rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega

private theorem cnt (t : ℕ) : (onCount 111 t : ℤ) =
    ∑ j ∈ Finset.range (2 * t + 1), if cell 111 t ((j : ℤ) - t) then (1 : ℤ) else 0 := by
  unfold onCount
  push_cast
  rfl

/-- Even rows from 6 on have exactly six ON cells. -/
private theorem countEven (t : ℕ) (ht : t % 2 = 0) (h6 : 6 ≤ t) : (onCount 111 t : ℤ) = 6 := by
  rw [cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 111 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        (if j = 2 * t - 6 then (1 : ℤ) else 0) + (if j = 2 * t - 4 then (1 : ℤ) else 0)
          + (if j = 2 * t - 3 then (1 : ℤ) else 0) + (if j = 2 * t - 2 then (1 : ℤ) else 0)
          + (if j = 2 * t - 1 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0) := by
    intro j _
    rw [pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> omega

/-- Odd rows from 5 on have exactly four OFF cells in the window. -/
private theorem countOdd (t : ℕ) (ht : t % 2 = 1) (h5 : 5 ≤ t) :
    (onCount 111 t : ℤ) = 2 * (t : ℤ) - 3 := by
  rw [cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 111 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        1 - ((if j = 2 * t - 4 then (1 : ℤ) else 0) + (if j = 2 * t - 3 then (1 : ℤ) else 0)
          + (if j = 2 * t - 2 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0)) := by
    intro j _
    rw [pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  split_ifs <;> omega

private theorem partialSum (n : ℕ) : a (n + 1) = a n + onCount 111 (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a267260.main := by
  have small : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 11 ∧ a 4 = 16 := by decide
  obtain ⟨v0, v1, v2, v3, v4⟩ := small
  have closed (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) =
      (((n : ℚ) ^ 2) - ((-1 : ℚ) ^ n - 4) * n + 4 * (-1 : ℚ) ^ n) / 2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [v4]
    | succ n hn ih =>
      rw [partialSum, Int.cast_add, ih]
      simp only [pow_succ (-1 : ℚ) n]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [(Nat.even_iff.mpr h).neg_one_pow, countOdd (n + 1) (by omega) (by omega)]
        push_cast
        ring
      · rw [(Nat.odd_iff.mpr h).neg_one_pow, countEven (n + 1) (by omega) (by omega)]
        push_cast
        ring
  refine ⟨closed, ?_⟩
  let f := PowerSeries.mk (fun n => (a n : ℚ))
  have expand : f * ((1 - X) ^ 3 * (1 + X) ^ 2) =
      f - f * X ^ 1 - 2 * (f * X ^ 2) + 2 * (f * X ^ 3) + f * X ^ 4 - f * X ^ 5 := by ring
  have num : (1 + 2 * X + X ^ 2 + X ^ 3 - X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 : ℚ⟦X⟧) =
      1 * X ^ 0 + 2 * (1 * X ^ 1) + 1 * X ^ 2 + 1 * X ^ 3 - 1 * X ^ 5 - 1 * X ^ 6 +
        2 * (1 * X ^ 7) - 1 * X ^ 8 := by ring
  rw [expand, num, ← map_ofNat C 2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, f, coeff_mk]
  by_cases hn : n < 9
  · interval_cases n <;> norm_num <;>
      simp (disch := decide) only [v0, v1, v2, v3, v4, closed] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.sub_zero]
    norm_num
    simp (disch := omega) only [closed]
    push_cast
    norm_num [pow_add]
    ring
