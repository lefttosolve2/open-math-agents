import OMAStatements.S_oeis_a331944

open PowerSeries

-- Problem: A331944: a(n)/ceiling(6^(n-7)) is the expected number of rolls of a fair 6-sided die in a game where the player starts at 0, advances the position by the outcome of the die's roll until exactly position n is reached. Positions beyond n are avoided by staying at the last visited position, but counting the rolls.
-- Upstream: formal-conjectures statements/oeis-a331944.lean:0 (declaration OMA.S_oeis_a331944.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: E(1..6) = 6 and E(7) = 7 by the recursion; for d ≥ 6 the recursion reads
-- E(d) = (6 + E(d-1) + ... + E(d-6))/6, and subtracting two consecutive instances gives
-- E(j+7) = (7/6) E(j+6) - (1/6) E(j). Since ceiling(6^(n-7)) = 6^(n-7) for n ≥ 7 (and 1 below),
-- a(j+14) = 6^(j+7) E(j+14) = 7 a(j+13) - 46656 a(j+7). The denominator of the g.f. is exactly
-- 1 - 7x + 46656x^7, so the g.f. follows by comparing coefficients, with a(1..13) computed.

open OMA.S_oeis_a331944 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331944.main := by
  have E0 : E 0 = 0 := by
    rw [E]
  have Erec : ∀ d : ℕ, E (d + 1) =
      (6 + ∑ k ∈ Finset.range 6, if k + 1 ≤ d + 1 then E (d - k) else 0) /
        ((min (d + 1) 6 : ℕ) : ℚ) := by
    intro d
    rw [E]
  have E1 : E 1 = 6 := by
    rw [Erec 0]
    norm_num [Finset.sum_range_succ, E0]
  have E2 : E 2 = 6 := by
    rw [Erec 1]
    norm_num [Finset.sum_range_succ, E0, E1]
  have E3 : E 3 = 6 := by
    rw [Erec 2]
    norm_num [Finset.sum_range_succ, E0, E1, E2]
  have E4 : E 4 = 6 := by
    rw [Erec 3]
    norm_num [Finset.sum_range_succ, E0, E1, E2, E3]
  have E5 : E 5 = 6 := by
    rw [Erec 4]
    norm_num [Finset.sum_range_succ, E0, E1, E2, E3, E4]
  have E6 : E 6 = 6 := by
    rw [Erec 5]
    norm_num [Finset.sum_range_succ, E0, E1, E2, E3, E4, E5]
  have Erec6 : ∀ j : ℕ, E (j + 6) =
      (6 + E (j + 5) + E (j + 4) + E (j + 3) + E (j + 2) + E (j + 1) + E j) / 6 := by
    intro j
    have h := Erec (j + 5)
    rw [show j + 5 + 1 = j + 6 from rfl] at h
    rw [h]
    have hs : ∀ k ∈ Finset.range 6,
        (if k + 1 ≤ j + 6 then E (j + 5 - k) else 0) = E (j + 5 - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact if_pos (by omega)
    rw [Finset.sum_congr rfl hs, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, show min (j + 6) 6 = 6 from Nat.min_eq_right (by omega),
      show j + 5 - 0 = j + 5 by omega, show j + 5 - 1 = j + 4 by omega,
      show j + 5 - 2 = j + 3 by omega, show j + 5 - 3 = j + 2 by omega,
      show j + 5 - 4 = j + 1 by omega, show j + 5 - 5 = j by omega]
    push_cast
    ring
  have Erec7 : ∀ j : ℕ, E (j + 7) = 7 / 6 * E (j + 6) - 1 / 6 * E j := by
    intro j
    rw [Erec6 (j + 1), Erec6 j]
    ring
  have hc1 : ∀ n : ℕ, n ≤ 7 → ⌈(6 : ℚ) ^ ((n : ℤ) - 7)⌉ = 1 := by
    intro n hn
    have h0 : (0 : ℚ) < (6 : ℚ) ^ ((n : ℤ) - 7) := zpow_pos (by norm_num) _
    have h1 : (6 : ℚ) ^ ((n : ℤ) - 7) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    rw [Int.ceil_eq_iff, Int.cast_one]
    exact ⟨by linarith, h1⟩
  have hc2 : ∀ j : ℕ, ⌈(6 : ℚ) ^ (((j + 7 : ℕ) : ℤ) - 7)⌉ = 6 ^ j := by
    intro j
    have e : ((j + 7 : ℕ) : ℤ) - 7 = (j : ℤ) := by omega
    have e2 : (6 : ℚ) ^ j = ((6 ^ j : ℤ) : ℚ) := by norm_num
    rw [e, zpow_natCast, e2, Int.ceil_intCast]
  have ha_small : ∀ n : ℕ, n ≤ 7 → a n = E n := by
    intro n hn
    rw [a, hc1 n hn]
    norm_num
  have ha7 : ∀ j : ℕ, a (j + 7) = E (j + 7) * (6 : ℚ) ^ j := by
    intro j
    rw [a, hc2 j]
    norm_num
  have hrec : ∀ n : ℕ, 14 ≤ n → a n = 7 * a (n - 1) - 46656 * a (n - 7) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 14 := ⟨n - 14, by omega⟩
    rw [show j + 14 - 1 = j + 13 by omega, show j + 14 - 7 = j + 7 by omega]
    have e1 : a (j + 14) = E (j + 14) * (6 : ℚ) ^ (j + 7) := ha7 (j + 7)
    have e2 : a (j + 13) = E (j + 13) * (6 : ℚ) ^ (j + 6) := ha7 (j + 6)
    have e3 : a (j + 7) = E (j + 7) * (6 : ℚ) ^ j := ha7 j
    have r : E (j + 14) = 7 / 6 * E (j + 13) - 1 / 6 * E (j + 7) := Erec7 (j + 7)
    rw [e1, e2, e3, r]
    ring
  refine ⟨?_, hrec⟩
  have E7 : E 7 = 7 := by
    have h : E 7 = (6 + E 6 + E 5 + E 4 + E 3 + E 2 + E 1) / 6 := Erec6 1
    rw [h, E6, E5, E4, E3, E2, E1]
    norm_num
  have E8 : E 8 = 43 / 6 := by
    rw [Erec7 1, E7, E1]
    norm_num
  have E9 : E 9 = 265 / 36 := by
    rw [Erec7 2, E8, E2]
    norm_num
  have E10 : E 10 = 1639 / 216 := by
    rw [Erec7 3, E9, E3]
    norm_num
  have E11 : E 11 = 10177 / 1296 := by
    rw [Erec7 4, E10, E4]
    norm_num
  have E12 : E 12 = 63463 / 7776 := by
    rw [Erec7 5, E11, E5]
    norm_num
  have E13 : E 13 = 397585 / 46656 := by
    rw [Erec7 6, E12, E6]
    norm_num
  have q1 : a 1 = 6 := by rw [ha_small 1 (by norm_num), E1]
  have q2 : a 2 = 6 := by rw [ha_small 2 (by norm_num), E2]
  have q3 : a 3 = 6 := by rw [ha_small 3 (by norm_num), E3]
  have q4 : a 4 = 6 := by rw [ha_small 4 (by norm_num), E4]
  have q5 : a 5 = 6 := by rw [ha_small 5 (by norm_num), E5]
  have q6 : a 6 = 6 := by rw [ha_small 6 (by norm_num), E6]
  have q7 : a 7 = 7 := by rw [ha_small 7 (by norm_num), E7]
  have q8 : a 8 = 43 := by
    rw [ha7 1, E8]
    norm_num
  have q9 : a 9 = 265 := by
    rw [ha7 2, E9]
    norm_num
  have q10 : a 10 = 1639 := by
    rw [ha7 3, E10]
    norm_num
  have q11 : a 11 = 10177 := by
    rw [ha7 4, E11]
    norm_num
  have q12 : a 12 = 63463 := by
    rw [ha7 5, E12]
    norm_num
  have q13 : a 13 = 397585 := by
    rw [ha7 6, E13]
    norm_num
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℚ,
      B = mk (fun n => if n = 0 then (0 : ℚ) else a n) := ⟨_, rfl⟩
  rw [← hB]
  have cB : ∀ m, coeff m B = if m = 0 then (0 : ℚ) else a m := by
    intro m
    rw [hB, coeff_mk]
  have h6 : (C (6 : ℚ) : PowerSeries ℚ) = 6 := map_ofNat _ 6
  have h7 : (C (7 : ℚ) : PowerSeries ℚ) = 7 := map_ofNat _ 7
  have h35 : (C (35 : ℚ) : PowerSeries ℚ) = 35 := map_ofNat _ 35
  have h36 : (C (36 : ℚ) : PowerSeries ℚ) = 36 := map_ofNat _ 36
  have h46656 : (C (46656 : ℚ) : PowerSeries ℚ) = 46656 := map_ofNat _ 46656
  have h233280 : (C (233280 : ℚ) : PowerSeries ℚ) = 233280 := map_ofNat _ 233280
  have h272160 : (C (272160 : ℚ) : PowerSeries ℚ) = 272160 := map_ofNat _ 272160
  have h278640 : (C (278640 : ℚ) : PowerSeries ℚ) = 278640 := map_ofNat _ 278640
  have h279720 : (C (279720 : ℚ) : PowerSeries ℚ) = 279720 := map_ofNat _ 279720
  have h279900 : (C (279900 : ℚ) : PowerSeries ℚ) = 279900 := map_ofNat _ 279900
  have h279930 : (C (279930 : ℚ) : PowerSeries ℚ) = 279930 := map_ofNat _ 279930
  have e : B * ((1 - 6 * X) ^ 2 *
      (1 + 5 * X + 24 * X ^ 2 + 108 * X ^ 3 +
        432 * X ^ 4 + 1296 * X ^ 5)) =
      B - C (7 : ℚ) * (B * X ^ 1) +
        C (46656 : ℚ) * (B * X ^ 7) := by
    rw [h7, h46656]
    ring
  have e2 : (X * (6 - 36 * X - 36 * X ^ 2 -
      36 * X ^ 3 - 36 * X ^ 4 - 36 * X ^ 5 -
      35 * X ^ 6 + 279930 * X ^ 7 + 279900 * X ^ 8 +
      279720 * X ^ 9 + 278640 * X ^ 10 + 272160 * X ^ 11 +
      233280 * X ^ 12) : PowerSeries ℚ) =
      C (6 : ℚ) * X ^ 1 - C (36 : ℚ) * X ^ 2 -
        C (36 : ℚ) * X ^ 3 - C (36 : ℚ) * X ^ 4 -
        C (36 : ℚ) * X ^ 5 - C (36 : ℚ) * X ^ 6 -
        C (35 : ℚ) * X ^ 7 +
        C (279930 : ℚ) * X ^ 8 +
        C (279900 : ℚ) * X ^ 9 +
        C (279720 : ℚ) * X ^ 10 +
        C (278640 : ℚ) * X ^ 11 +
        C (272160 : ℚ) * X ^ 12 +
        C (233280 : ℚ) * X ^ 13 := by
    rw [h6, h36, h35, h279930, h279900, h279720, h278640, h272160, h233280]
    ring
  refine e.trans (Eq.trans ?_ e2.symm)
  ext m
  simp only [map_add, map_sub, coeff_C_mul]
  rcases Nat.lt_or_ge m 14 with hm | hm
  · interval_cases m <;> simp only [coeff_mul_X_pow', cB, coeff_X_pow] <;>
      norm_num [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 14 := ⟨m - 14, by omega⟩
    have t0 : coeff (k + 14) B = a (k + 14) := by
      rw [cB, if_neg (show ¬(k + 14 = 0) by omega)]
    have t1 : coeff (k + 14) (B * X ^ 1) = a (k + 13) := by
      rw [show k + 14 = k + 13 + 1 by omega, coeff_mul_X_pow, cB,
        if_neg (show ¬(k + 13 = 0) by omega)]
    have t7 : coeff (k + 14) (B * X ^ 7) = a (k + 7) := by
      rw [show k + 14 = k + 7 + 7 by omega, coeff_mul_X_pow, cB,
        if_neg (show ¬(k + 7 = 0) by omega)]
    have u1 : coeff (k + 14) (X ^ 1 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 1) by omega)]
    have u2 : coeff (k + 14) (X ^ 2 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 2) by omega)]
    have u3 : coeff (k + 14) (X ^ 3 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 3) by omega)]
    have u4 : coeff (k + 14) (X ^ 4 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 4) by omega)]
    have u5 : coeff (k + 14) (X ^ 5 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 5) by omega)]
    have u6 : coeff (k + 14) (X ^ 6 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 6) by omega)]
    have u7 : coeff (k + 14) (X ^ 7 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 7) by omega)]
    have u8 : coeff (k + 14) (X ^ 8 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 8) by omega)]
    have u9 : coeff (k + 14) (X ^ 9 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 9) by omega)]
    have u10 : coeff (k + 14) (X ^ 10 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 10) by omega)]
    have u11 : coeff (k + 14) (X ^ 11 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 11) by omega)]
    have u12 : coeff (k + 14) (X ^ 12 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 12) by omega)]
    have u13 : coeff (k + 14) (X ^ 13 : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (show ¬(k + 14 = 13) by omega)]
    have hq : a (k + 14) = 7 * a (k + 13) - 46656 * a (k + 7) := by
      have h := hrec (k + 14) (by omega)
      rw [show k + 14 - 1 = k + 13 by omega, show k + 14 - 7 = k + 7 by omega] at h
      exact h
    rw [t0, t1, t7, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]
    linear_combination hq