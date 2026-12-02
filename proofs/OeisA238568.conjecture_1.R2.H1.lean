import OMAReductions.R_OeisA238568_conjecture_1_R2

namespace OMA.A238568

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all (fun d => decide (2 ≤ d → ¬ d ∣ p))

private theorem trialPrime_iff (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  simp only [trialPrime, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d h₂ hsqrt => h d hsqrt h₂⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d hsqrt h₂ => h d h₂ hsqrt⟩

private def countPrimes (m : ℕ) : ℕ :=
  (List.range (m + 1)).countP trialPrime

private theorem countPrimes_eq (m : ℕ) : countPrimes m = Nat.primeCounting m := by
  unfold countPrimes Nat.primeCounting Nat.primeCounting' Nat.count
  apply List.countP_congr
  intro p _
  simpa only [decide_eq_true_eq] using trialPrime_iff p

private def countInterval (start width : ℕ) : ℕ :=
  (List.range' start width).countP trialPrime

private theorem countPrimes_add (m d : ℕ) :
    countPrimes (m + d) = countPrimes m + countInterval (m + 1) d := by
  have hs : m + d + 1 = (m + 1) + d := Nat.add_right_comm m d 1
  simp only [countPrimes, countInterval, List.range_eq_range', hs,
    ← List.range'_append_1 (s := 0) (m := m + 1) (n := d),
    List.countP_append, Nat.zero_add]

private theorem countPrimes_step {m d c delta : ℕ}
    (before : countPrimes m = c) (more : countInterval (m + 1) d = delta) :
    countPrimes (m + d) = c + delta := by
  rw [countPrimes_add, before, more]

-- Count each prime-counting interval once, in blocks of at most 48 integers.
private theorem count_0 : countPrimes 0 = 0 := by decide +kernel

private theorem count_2 : countPrimes 2 = 1 :=
  countPrimes_step (d := 2) (delta := 1) count_0 (by decide +kernel)

private theorem count_3 : countPrimes 3 = 2 :=
  countPrimes_step (d := 1) (delta := 1) count_2 (by decide +kernel)

private theorem count_12 : countPrimes 12 = 5 :=
  countPrimes_step (d := 9) (delta := 3) count_3 (by decide +kernel)

private theorem count_13 : countPrimes 13 = 6 :=
  countPrimes_step (d := 1) (delta := 1) count_12 (by decide +kernel)

private theorem count_14 : countPrimes 14 = 6 :=
  countPrimes_step (d := 1) (delta := 0) count_13 (by decide +kernel)

private theorem count_15 : countPrimes 15 = 6 :=
  countPrimes_step (d := 1) (delta := 0) count_14 (by decide +kernel)

private theorem count_18 : countPrimes 18 = 7 :=
  countPrimes_step (d := 3) (delta := 1) count_15 (by decide +kernel)

private theorem count_19 : countPrimes 19 = 8 :=
  countPrimes_step (d := 1) (delta := 1) count_18 (by decide +kernel)

private theorem count_21 : countPrimes 21 = 8 :=
  countPrimes_step (d := 2) (delta := 0) count_19 (by decide +kernel)

private theorem count_22 : countPrimes 22 = 8 :=
  countPrimes_step (d := 1) (delta := 0) count_21 (by decide +kernel)

private theorem count_32 : countPrimes 32 = 11 :=
  countPrimes_step (d := 10) (delta := 3) count_22 (by decide +kernel)

private theorem count_45 : countPrimes 45 = 14 :=
  countPrimes_step (d := 13) (delta := 3) count_32 (by decide +kernel)

private theorem count_48 : countPrimes 48 = 15 :=
  countPrimes_step (d := 3) (delta := 1) count_45 (by decide +kernel)

private theorem count_52 : countPrimes 52 = 15 :=
  countPrimes_step (d := 4) (delta := 0) count_48 (by decide +kernel)

private theorem count_60 : countPrimes 60 = 17 :=
  countPrimes_step (d := 8) (delta := 2) count_52 (by decide +kernel)

private theorem count_76 : countPrimes 76 = 21 :=
  countPrimes_step (d := 16) (delta := 4) count_60 (by decide +kernel)

private theorem count_84 : countPrimes 84 = 23 :=
  countPrimes_step (d := 8) (delta := 2) count_76 (by decide +kernel)

private theorem count_88 : countPrimes 88 = 23 :=
  countPrimes_step (d := 4) (delta := 0) count_84 (by decide +kernel)

private theorem count_93 : countPrimes 93 = 24 :=
  countPrimes_step (d := 5) (delta := 1) count_88 (by decide +kernel)

private theorem count_102 : countPrimes 102 = 26 :=
  countPrimes_step (d := 9) (delta := 2) count_93 (by decide +kernel)

private theorem count_108 : countPrimes 108 = 28 :=
  countPrimes_step (d := 6) (delta := 2) count_102 (by decide +kernel)

private theorem count_115 : countPrimes 115 = 30 :=
  countPrimes_step (d := 7) (delta := 2) count_108 (by decide +kernel)

private theorem count_116 : countPrimes 116 = 30 :=
  countPrimes_step (d := 1) (delta := 0) count_115 (by decide +kernel)

private theorem count_138 : countPrimes 138 = 33 :=
  countPrimes_step (d := 22) (delta := 3) count_116 (by decide +kernel)

private theorem count_162 : countPrimes 162 = 37 :=
  countPrimes_step (d := 24) (delta := 4) count_138 (by decide +kernel)

private theorem count_165 : countPrimes 165 = 38 :=
  countPrimes_step (d := 3) (delta := 1) count_162 (by decide +kernel)

private theorem count_170 : countPrimes 170 = 39 :=
  countPrimes_step (d := 5) (delta := 1) count_165 (by decide +kernel)

private theorem count_185 : countPrimes 185 = 42 :=
  countPrimes_step (d := 15) (delta := 3) count_170 (by decide +kernel)

private theorem count_196 : countPrimes 196 = 44 :=
  countPrimes_step (d := 11) (delta := 2) count_185 (by decide +kernel)

private theorem count_216 : countPrimes 216 = 47 :=
  countPrimes_step (d := 20) (delta := 3) count_196 (by decide +kernel)

private theorem count_225 : countPrimes 225 = 48 :=
  countPrimes_step (d := 9) (delta := 1) count_216 (by decide +kernel)

private theorem count_250 : countPrimes 250 = 53 :=
  countPrimes_step (d := 25) (delta := 5) count_225 (by decide +kernel)

private theorem count_265 : countPrimes 265 = 56 :=
  countPrimes_step (d := 15) (delta := 3) count_250 (by decide +kernel)

private theorem count_288 : countPrimes 288 = 61 :=
  countPrimes_step (d := 23) (delta := 5) count_265 (by decide +kernel)

private theorem count_301 : countPrimes 301 = 62 :=
  countPrimes_step (d := 13) (delta := 1) count_288 (by decide +kernel)

private theorem count_306 : countPrimes 306 = 62 :=
  countPrimes_step (d := 5) (delta := 0) count_301 (by decide +kernel)

private theorem count_329 : countPrimes 329 = 66 :=
  countPrimes_step (d := 23) (delta := 4) count_306 (by decide +kernel)

private theorem count_336 : countPrimes 336 = 67 :=
  countPrimes_step (d := 7) (delta := 1) count_329 (by decide +kernel)

private theorem count_342 : countPrimes 342 = 68 :=
  countPrimes_step (d := 6) (delta := 1) count_336 (by decide +kernel)

private theorem count_351 : countPrimes 351 = 70 :=
  countPrimes_step (d := 9) (delta := 2) count_342 (by decide +kernel)

private theorem count_399 : countPrimes 399 = 78 :=
  countPrimes_step (d := 48) (delta := 8) count_351 (by decide +kernel)

private theorem count_410 : countPrimes 410 = 80 :=
  countPrimes_step (d := 11) (delta := 2) count_399 (by decide +kernel)

private theorem count_458 : countPrimes 458 = 88 :=
  countPrimes_step (d := 48) (delta := 8) count_410 (by decide +kernel)

private theorem count_506 : countPrimes 506 = 96 :=
  countPrimes_step (d := 48) (delta := 8) count_458 (by decide +kernel)

private theorem count_554 : countPrimes 554 = 101 :=
  countPrimes_step (d := 48) (delta := 5) count_506 (by decide +kernel)

private theorem count_560 : countPrimes 560 = 102 :=
  countPrimes_step (d := 6) (delta := 1) count_554 (by decide +kernel)

private theorem count_608 : countPrimes 608 = 111 :=
  countPrimes_step (d := 48) (delta := 9) count_560 (by decide +kernel)

private theorem count_656 : countPrimes 656 = 119 :=
  countPrimes_step (d := 48) (delta := 8) count_608 (by decide +kernel)

private theorem count_704 : countPrimes 704 = 126 :=
  countPrimes_step (d := 48) (delta := 7) count_656 (by decide +kernel)

private theorem count_752 : countPrimes 752 = 133 :=
  countPrimes_step (d := 48) (delta := 7) count_704 (by decide +kernel)

private theorem count_784 : countPrimes 784 = 137 :=
  countPrimes_step (d := 32) (delta := 4) count_752 (by decide +kernel)

private theorem count_832 : countPrimes 832 = 145 :=
  countPrimes_step (d := 48) (delta := 8) count_784 (by decide +kernel)

private theorem count_880 : countPrimes 880 = 151 :=
  countPrimes_step (d := 48) (delta := 6) count_832 (by decide +kernel)

private theorem count_928 : countPrimes 928 = 157 :=
  countPrimes_step (d := 48) (delta := 6) count_880 (by decide +kernel)

private theorem count_976 : countPrimes 976 = 164 :=
  countPrimes_step (d := 48) (delta := 7) count_928 (by decide +kernel)

private theorem count_1003 : countPrimes 1003 = 168 :=
  countPrimes_step (d := 27) (delta := 4) count_976 (by decide +kernel)

private theorem count_1051 : countPrimes 1051 = 177 :=
  countPrimes_step (d := 48) (delta := 9) count_1003 (by decide +kernel)

private theorem count_1099 : countPrimes 1099 = 184 :=
  countPrimes_step (d := 48) (delta := 7) count_1051 (by decide +kernel)

private theorem count_1147 : countPrimes 1147 = 189 :=
  countPrimes_step (d := 48) (delta := 5) count_1099 (by decide +kernel)

private theorem count_1160 : countPrimes 1160 = 191 :=
  countPrimes_step (d := 13) (delta := 2) count_1147 (by decide +kernel)

private theorem count_1208 : countPrimes 1208 = 197 :=
  countPrimes_step (d := 48) (delta := 6) count_1160 (by decide +kernel)

private theorem count_1256 : countPrimes 1256 = 204 :=
  countPrimes_step (d := 48) (delta := 7) count_1208 (by decide +kernel)

private theorem count_1304 : countPrimes 1304 = 213 :=
  countPrimes_step (d := 48) (delta := 9) count_1256 (by decide +kernel)

private theorem count_1352 : countPrimes 1352 = 217 :=
  countPrimes_step (d := 48) (delta := 4) count_1304 (by decide +kernel)

private theorem count_1400 : countPrimes 1400 = 222 :=
  countPrimes_step (d := 48) (delta := 5) count_1352 (by decide +kernel)

private theorem count_1448 : countPrimes 1448 = 229 :=
  countPrimes_step (d := 48) (delta := 7) count_1400 (by decide +kernel)

private theorem count_1496 : countPrimes 1496 = 238 :=
  countPrimes_step (d := 48) (delta := 9) count_1448 (by decide +kernel)

private theorem count_1544 : countPrimes 1544 = 243 :=
  countPrimes_step (d := 48) (delta := 5) count_1496 (by decide +kernel)

private theorem count_1592 : countPrimes 1592 = 250 :=
  countPrimes_step (d := 48) (delta := 7) count_1544 (by decide +kernel)

private theorem count_1640 : countPrimes 1640 = 259 :=
  countPrimes_step (d := 48) (delta := 9) count_1592 (by decide +kernel)

private theorem count_1688 : countPrimes 1688 = 263 :=
  countPrimes_step (d := 48) (delta := 4) count_1640 (by decide +kernel)

private theorem count_1736 : countPrimes 1736 = 270 :=
  countPrimes_step (d := 48) (delta := 7) count_1688 (by decide +kernel)

private theorem count_1784 : countPrimes 1784 = 276 :=
  countPrimes_step (d := 48) (delta := 6) count_1736 (by decide +kernel)

private theorem count_1832 : countPrimes 1832 = 282 :=
  countPrimes_step (d := 48) (delta := 6) count_1784 (by decide +kernel)

private theorem count_1880 : countPrimes 1880 = 289 :=
  countPrimes_step (d := 48) (delta := 7) count_1832 (by decide +kernel)

private theorem count_1928 : countPrimes 1928 = 293 :=
  countPrimes_step (d := 48) (delta := 4) count_1880 (by decide +kernel)

private theorem count_1972 : countPrimes 1972 = 297 :=
  countPrimes_step (d := 44) (delta := 4) count_1928 (by decide +kernel)

private theorem count_2020 : countPrimes 2020 = 306 :=
  countPrimes_step (d := 48) (delta := 9) count_1972 (by decide +kernel)

private theorem count_2068 : countPrimes 2068 = 311 :=
  countPrimes_step (d := 48) (delta := 5) count_2020 (by decide +kernel)

private theorem count_2116 : countPrimes 2116 = 319 :=
  countPrimes_step (d := 48) (delta := 8) count_2068 (by decide +kernel)

private theorem count_2164 : countPrimes 2164 = 326 :=
  countPrimes_step (d := 48) (delta := 7) count_2116 (by decide +kernel)

private theorem count_2212 : countPrimes 2212 = 329 :=
  countPrimes_step (d := 48) (delta := 3) count_2164 (by decide +kernel)

private theorem count_2260 : countPrimes 2260 = 335 :=
  countPrimes_step (d := 48) (delta := 6) count_2212 (by decide +kernel)

private theorem count_2308 : countPrimes 2308 = 342 :=
  countPrimes_step (d := 48) (delta := 7) count_2260 (by decide +kernel)

private theorem count_2356 : countPrimes 2356 = 349 :=
  countPrimes_step (d := 48) (delta := 7) count_2308 (by decide +kernel)

private theorem count_2404 : countPrimes 2404 = 357 :=
  countPrimes_step (d := 48) (delta := 8) count_2356 (by decide +kernel)

private theorem count_2452 : countPrimes 2452 = 363 :=
  countPrimes_step (d := 48) (delta := 6) count_2404 (by decide +kernel)

private theorem count_2475 : countPrimes 2475 = 366 :=
  countPrimes_step (d := 23) (delta := 3) count_2452 (by decide +kernel)

private theorem positive_from_witness (n k c : ℕ) (hcount : countPrimes (k * n) = c)
    (valid : 1 ≤ k ∧ k < n ∧ trialPrime (n ^ 2 - c) = true) :
    0 < OeisA238568.a n := by
  obtain ⟨hk₁, hk₂, hPrime⟩ := valid
  have hpi : Nat.primeCounting (k * n) = c := (countPrimes_eq _).symm.trans hcount
  have hp : (n ^ 2 - Nat.primeCounting (k * n)).Prime := by
    rw [hpi]
    exact (trialPrime_iff _).mp hPrime
  unfold OeisA238568.a
  exact Finset.card_pos.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk₁, hk₂⟩, hp⟩⟩

-- For each n, use a certified k with 1 ≤ k < n and n² - π(k n) prime.

private theorem case_2 : 0 < OeisA238568.a 2 :=
  positive_from_witness 2 1 1 count_2 (by decide +kernel)

private theorem case_3 : 0 < OeisA238568.a 3 :=
  positive_from_witness 3 1 2 count_3 (by decide +kernel)

private theorem case_4 : 0 < OeisA238568.a 4 :=
  positive_from_witness 4 3 5 count_12 (by decide +kernel)

private theorem case_5 : 0 < OeisA238568.a 5 :=
  positive_from_witness 5 3 6 count_15 (by decide +kernel)

private theorem case_6 : 0 < OeisA238568.a 6 :=
  positive_from_witness 6 2 5 count_12 (by decide +kernel)

private theorem case_7 : 0 < OeisA238568.a 7 :=
  positive_from_witness 7 2 6 count_14 (by decide +kernel)

private theorem case_8 : 0 < OeisA238568.a 8 :=
  positive_from_witness 8 4 11 count_32 (by decide +kernel)

private theorem case_9 : 0 < OeisA238568.a 9 :=
  positive_from_witness 9 5 14 count_45 (by decide +kernel)

private theorem case_10 : 0 < OeisA238568.a 10 :=
  positive_from_witness 10 6 17 count_60 (by decide +kernel)

private theorem case_11 : 0 < OeisA238568.a 11 :=
  positive_from_witness 11 2 8 count_22 (by decide +kernel)

private theorem case_12 : 0 < OeisA238568.a 12 :=
  positive_from_witness 12 1 5 count_12 (by decide +kernel)

private theorem case_13 : 0 < OeisA238568.a 13 :=
  positive_from_witness 13 1 6 count_13 (by decide +kernel)

private theorem case_14 : 0 < OeisA238568.a 14 :=
  positive_from_witness 14 6 23 count_84 (by decide +kernel)

private theorem case_15 : 0 < OeisA238568.a 15 :=
  positive_from_witness 15 3 14 count_45 (by decide +kernel)

private theorem case_16 : 0 < OeisA238568.a 16 :=
  positive_from_witness 16 3 15 count_48 (by decide +kernel)

private theorem case_17 : 0 < OeisA238568.a 17 :=
  positive_from_witness 17 6 26 count_102 (by decide +kernel)

private theorem case_18 : 0 < OeisA238568.a 18 :=
  positive_from_witness 18 1 7 count_18 (by decide +kernel)

private theorem case_19 : 0 < OeisA238568.a 19 :=
  positive_from_witness 19 1 8 count_19 (by decide +kernel)

private theorem case_20 : 0 < OeisA238568.a 20 :=
  positive_from_witness 20 3 17 count_60 (by decide +kernel)

private theorem case_21 : 0 < OeisA238568.a 21 :=
  positive_from_witness 21 1 8 count_21 (by decide +kernel)

private theorem case_22 : 0 < OeisA238568.a 22 :=
  positive_from_witness 22 4 23 count_88 (by decide +kernel)

private theorem case_23 : 0 < OeisA238568.a 23 :=
  positive_from_witness 23 5 30 count_115 (by decide +kernel)

private theorem case_24 : 0 < OeisA238568.a 24 :=
  positive_from_witness 24 14 67 count_336 (by decide +kernel)

private theorem case_25 : 0 < OeisA238568.a 25 :=
  positive_from_witness 25 9 48 count_225 (by decide +kernel)

private theorem case_26 : 0 < OeisA238568.a 26 :=
  positive_from_witness 26 2 15 count_52 (by decide +kernel)

private theorem case_27 : 0 < OeisA238568.a 27 :=
  positive_from_witness 27 4 28 count_108 (by decide +kernel)

private theorem case_28 : 0 < OeisA238568.a 28 :=
  positive_from_witness 28 3 23 count_84 (by decide +kernel)

private theorem case_29 : 0 < OeisA238568.a 29 :=
  positive_from_witness 29 4 30 count_116 (by decide +kernel)

private theorem case_30 : 0 < OeisA238568.a 30 :=
  positive_from_witness 30 2 17 count_60 (by decide +kernel)

private theorem case_31 : 0 < OeisA238568.a 31 :=
  positive_from_witness 31 3 24 count_93 (by decide +kernel)

private theorem case_32 : 0 < OeisA238568.a 32 :=
  positive_from_witness 32 1 11 count_32 (by decide +kernel)

private theorem case_33 : 0 < OeisA238568.a 33 :=
  positive_from_witness 33 5 38 count_165 (by decide +kernel)

private theorem case_34 : 0 < OeisA238568.a 34 :=
  positive_from_witness 34 5 39 count_170 (by decide +kernel)

private theorem case_35 : 0 < OeisA238568.a 35 :=
  positive_from_witness 35 16 102 count_560 (by decide +kernel)

private theorem case_36 : 0 < OeisA238568.a 36 :=
  positive_from_witness 36 6 47 count_216 (by decide +kernel)

private theorem case_37 : 0 < OeisA238568.a 37 :=
  positive_from_witness 37 5 42 count_185 (by decide +kernel)

private theorem case_38 : 0 < OeisA238568.a 38 :=
  positive_from_witness 38 2 21 count_76 (by decide +kernel)

private theorem case_39 : 0 < OeisA238568.a 39 :=
  positive_from_witness 39 9 70 count_351 (by decide +kernel)

private theorem case_40 : 0 < OeisA238568.a 40 :=
  positive_from_witness 40 29 191 count_1160 (by decide +kernel)

private theorem case_41 : 0 < OeisA238568.a 41 :=
  positive_from_witness 41 10 80 count_410 (by decide +kernel)

private theorem case_42 : 0 < OeisA238568.a 42 :=
  positive_from_witness 42 2 23 count_84 (by decide +kernel)

private theorem case_43 : 0 < OeisA238568.a 43 :=
  positive_from_witness 43 7 62 count_301 (by decide +kernel)

private theorem case_44 : 0 < OeisA238568.a 44 :=
  positive_from_witness 44 2 23 count_88 (by decide +kernel)

private theorem case_45 : 0 < OeisA238568.a 45 :=
  positive_from_witness 45 1 14 count_45 (by decide +kernel)

private theorem case_46 : 0 < OeisA238568.a 46 :=
  positive_from_witness 46 3 33 count_138 (by decide +kernel)

private theorem case_47 : 0 < OeisA238568.a 47 :=
  positive_from_witness 47 7 66 count_329 (by decide +kernel)

private theorem case_48 : 0 < OeisA238568.a 48 :=
  positive_from_witness 48 6 61 count_288 (by decide +kernel)

private theorem case_49 : 0 < OeisA238568.a 49 :=
  positive_from_witness 49 4 44 count_196 (by decide +kernel)

private theorem case_50 : 0 < OeisA238568.a 50 :=
  positive_from_witness 50 5 53 count_250 (by decide +kernel)

private theorem case_51 : 0 < OeisA238568.a 51 :=
  positive_from_witness 51 6 62 count_306 (by decide +kernel)

private theorem case_52 : 0 < OeisA238568.a 52 :=
  positive_from_witness 52 1 15 count_52 (by decide +kernel)

private theorem case_53 : 0 < OeisA238568.a 53 :=
  positive_from_witness 53 5 56 count_265 (by decide +kernel)

private theorem case_54 : 0 < OeisA238568.a 54 :=
  positive_from_witness 54 3 37 count_162 (by decide +kernel)

private theorem case_55 : 0 < OeisA238568.a 55 :=
  positive_from_witness 55 45 366 count_2475 (by decide +kernel)

private theorem case_56 : 0 < OeisA238568.a 56 :=
  positive_from_witness 56 14 137 count_784 (by decide +kernel)

private theorem case_57 : 0 < OeisA238568.a 57 :=
  positive_from_witness 57 6 68 count_342 (by decide +kernel)

private theorem case_58 : 0 < OeisA238568.a 58 :=
  positive_from_witness 58 34 297 count_1972 (by decide +kernel)

private theorem case_59 : 0 < OeisA238568.a 59 :=
  positive_from_witness 59 17 168 count_1003 (by decide +kernel)

private theorem case_60 : 0 < OeisA238568.a 60 :=
  positive_from_witness 60 1 17 count_60 (by decide +kernel)

theorem positive_of_le_sixty (n : ℕ) (hn : 1 < n) (h60 : n ≤ 60) :
    0 < OeisA238568.a n := by
  interval_cases n
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60

end OMA.A238568

theorem OMA.solution : OMA.R_OeisA238568_conjecture_1_R2.H1 :=
  OMA.A238568.positive_of_le_sixty
