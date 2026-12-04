import OMAReductions.R_oeis_a189024_R1

-- Step oeis-a189024.R1.H1: hypothesis H1 of reduction oeis-a189024.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 126 < n → n ≤ 5000 → ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n



-- Finite range of the prime interval conjecture in OEIS A189024.
-- @Interne52105110 formalized the statement, and @goldjoshua81-dev supplied its finite-range reduction.
namespace OMA.S_oeis_a189024


private def covered (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n

private theorem interval_prime {n p d : ℕ} (hp : p.Prime) (hn : p ≤ n)
    (hu : n ≤ p+d) (hd : d^2 < p) : covered n := by
  have hsq : d^2 < n := lt_of_lt_of_le hd hn
  have hreal : (d : ℝ)^2 < (n : ℝ) := by exact_mod_cast hsq
  have hroot : (d : ℝ) < Real.sqrt n := Real.lt_sqrt_of_sq_lt hreal
  have hb : (n : ℝ) ≤ (p : ℝ) + d := by exact_mod_cast hu
  exact ⟨p, hp, by linarith, hn⟩



private theorem span_127 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 256) : covered n := by
  by_cases h138 : n ≤ 138
  · exact interval_prime (p := 127) (d := 11) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h150 : n ≤ 150
  · exact interval_prime (p := 139) (d := 11) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h163 : n ≤ 163
  · exact interval_prime (p := 151) (d := 12) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h175 : n ≤ 175
  · exact interval_prime (p := 163) (d := 12) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h186 : n ≤ 186
  · exact interval_prime (p := 173) (d := 13) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h194 : n ≤ 194
  · exact interval_prime (p := 181) (d := 13) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h206 : n ≤ 206
  · exact interval_prime (p := 193) (d := 13) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h213 : n ≤ 213
  · exact interval_prime (p := 199) (d := 14) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h225 : n ≤ 225
  · exact interval_prime (p := 211) (d := 14) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h237 : n ≤ 237
  · exact interval_prime (p := 223) (d := 14) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h248 : n ≤ 248
  · exact interval_prime (p := 233) (d := 15) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 241) (d := 15) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_257 (n : ℕ) (hlo : 257 ≤ n) (hhi : n ≤ 441) : covered n := by
  by_cases h273 : n ≤ 273
  · exact interval_prime (p := 257) (d := 16) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h287 : n ≤ 287
  · exact interval_prime (p := 271) (d := 16) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h299 : n ≤ 299
  · exact interval_prime (p := 283) (d := 16) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h310 : n ≤ 310
  · exact interval_prime (p := 293) (d := 17) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h328 : n ≤ 328
  · exact interval_prime (p := 311) (d := 17) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h334 : n ≤ 334
  · exact interval_prime (p := 317) (d := 17) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h349 : n ≤ 349
  · exact interval_prime (p := 331) (d := 18) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h367 : n ≤ 367
  · exact interval_prime (p := 349) (d := 18) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h386 : n ≤ 386
  · exact interval_prime (p := 367) (d := 19) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h402 : n ≤ 402
  · exact interval_prime (p := 383) (d := 19) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h421 : n ≤ 421
  · exact interval_prime (p := 401) (d := 20) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 421) (d := 20) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_442 (n : ℕ) (hlo : 442 ≤ n) (hhi : n ≤ 703) : covered n := by
  by_cases h459 : n ≤ 459
  · exact interval_prime (p := 439) (d := 20) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h478 : n ≤ 478
  · exact interval_prime (p := 457) (d := 21) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h500 : n ≤ 500
  · exact interval_prime (p := 479) (d := 21) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h521 : n ≤ 521
  · exact interval_prime (p := 499) (d := 22) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h543 : n ≤ 543
  · exact interval_prime (p := 521) (d := 22) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h564 : n ≤ 564
  · exact interval_prime (p := 541) (d := 23) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h586 : n ≤ 586
  · exact interval_prime (p := 563) (d := 23) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h611 : n ≤ 611
  · exact interval_prime (p := 587) (d := 24) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h631 : n ≤ 631
  · exact interval_prime (p := 607) (d := 24) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h656 : n ≤ 656
  · exact interval_prime (p := 631) (d := 25) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h678 : n ≤ 678
  · exact interval_prime (p := 653) (d := 25) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 677) (d := 26) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_704 (n : ℕ) (hlo : 704 ≤ n) (hhi : n ≤ 1002) : covered n := by
  by_cases h727 : n ≤ 727
  · exact interval_prime (p := 701) (d := 26) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h753 : n ≤ 753
  · exact interval_prime (p := 727) (d := 26) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h778 : n ≤ 778
  · exact interval_prime (p := 751) (d := 27) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h800 : n ≤ 800
  · exact interval_prime (p := 773) (d := 27) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h825 : n ≤ 825
  · exact interval_prime (p := 797) (d := 28) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h851 : n ≤ 851
  · exact interval_prime (p := 823) (d := 28) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h867 : n ≤ 867
  · exact interval_prime (p := 839) (d := 28) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h892 : n ≤ 892
  · exact interval_prime (p := 863) (d := 29) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h916 : n ≤ 916
  · exact interval_prime (p := 887) (d := 29) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h941 : n ≤ 941
  · exact interval_prime (p := 911) (d := 30) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h971 : n ≤ 971
  · exact interval_prime (p := 941) (d := 30) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 971) (d := 31) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_1003 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1355) : covered n := by
  by_cases h1028 : n ≤ 1028
  · exact interval_prime (p := 997) (d := 31) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1052 : n ≤ 1052
  · exact interval_prime (p := 1021) (d := 31) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1083 : n ≤ 1083
  · exact interval_prime (p := 1051) (d := 32) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1101 : n ≤ 1101
  · exact interval_prime (p := 1069) (d := 32) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1130 : n ≤ 1130
  · exact interval_prime (p := 1097) (d := 33) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1162 : n ≤ 1162
  · exact interval_prime (p := 1129) (d := 33) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1197 : n ≤ 1197
  · exact interval_prime (p := 1163) (d := 34) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1227 : n ≤ 1227
  · exact interval_prime (p := 1193) (d := 34) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1257 : n ≤ 1257
  · exact interval_prime (p := 1223) (d := 34) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1284 : n ≤ 1284
  · exact interval_prime (p := 1249) (d := 35) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1318 : n ≤ 1318
  · exact interval_prime (p := 1283) (d := 35) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 1319) (d := 36) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_1356 (n : ℕ) (hlo : 1356 ≤ n) (hhi : n ≤ 1738) : covered n := by
  by_cases h1363 : n ≤ 1363
  · exact interval_prime (p := 1327) (d := 36) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1397 : n ≤ 1397
  · exact interval_prime (p := 1361) (d := 36) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1418 : n ≤ 1418
  · exact interval_prime (p := 1381) (d := 37) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1446 : n ≤ 1446
  · exact interval_prime (p := 1409) (d := 37) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1485 : n ≤ 1485
  · exact interval_prime (p := 1447) (d := 38) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1521 : n ≤ 1521
  · exact interval_prime (p := 1483) (d := 38) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1549 : n ≤ 1549
  · exact interval_prime (p := 1511) (d := 38) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1588 : n ≤ 1588
  · exact interval_prime (p := 1549) (d := 39) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1622 : n ≤ 1622
  · exact interval_prime (p := 1583) (d := 39) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1661 : n ≤ 1661
  · exact interval_prime (p := 1621) (d := 40) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1697 : n ≤ 1697
  · exact interval_prime (p := 1657) (d := 40) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 1697) (d := 41) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_1739 (n : ℕ) (hlo : 1739 ≤ n) (hhi : n ≤ 2199) : covered n := by
  by_cases h1774 : n ≤ 1774
  · exact interval_prime (p := 1733) (d := 41) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1800 : n ≤ 1800
  · exact interval_prime (p := 1759) (d := 41) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1843 : n ≤ 1843
  · exact interval_prime (p := 1801) (d := 42) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1873 : n ≤ 1873
  · exact interval_prime (p := 1831) (d := 42) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1916 : n ≤ 1916
  · exact interval_prime (p := 1873) (d := 43) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1956 : n ≤ 1956
  · exact interval_prime (p := 1913) (d := 43) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h1995 : n ≤ 1995
  · exact interval_prime (p := 1951) (d := 44) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2037 : n ≤ 2037
  · exact interval_prime (p := 1993) (d := 44) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2074 : n ≤ 2074
  · exact interval_prime (p := 2029) (d := 45) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2114 : n ≤ 2114
  · exact interval_prime (p := 2069) (d := 45) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2158 : n ≤ 2158
  · exact interval_prime (p := 2113) (d := 45) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 2153) (d := 46) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_2200 (n : ℕ) (hlo : 2200 ≤ n) (hhi : n ≤ 2684) : covered n := by
  by_cases h2225 : n ≤ 2225
  · exact interval_prime (p := 2179) (d := 46) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2268 : n ≤ 2268
  · exact interval_prime (p := 2221) (d := 47) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2316 : n ≤ 2316
  · exact interval_prime (p := 2269) (d := 47) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2359 : n ≤ 2359
  · exact interval_prime (p := 2311) (d := 48) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2405 : n ≤ 2405
  · exact interval_prime (p := 2357) (d := 48) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2447 : n ≤ 2447
  · exact interval_prime (p := 2399) (d := 48) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2496 : n ≤ 2496
  · exact interval_prime (p := 2447) (d := 49) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2526 : n ≤ 2526
  · exact interval_prime (p := 2477) (d := 49) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2571 : n ≤ 2571
  · exact interval_prime (p := 2521) (d := 50) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2607 : n ≤ 2607
  · exact interval_prime (p := 2557) (d := 50) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2643 : n ≤ 2643
  · exact interval_prime (p := 2593) (d := 50) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 2633) (d := 51) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_2685 (n : ℕ) (hlo : 2685 ≤ n) (hhi : n ≤ 3273) : covered n := by
  by_cases h2734 : n ≤ 2734
  · exact interval_prime (p := 2683) (d := 51) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2783 : n ≤ 2783
  · exact interval_prime (p := 2731) (d := 52) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2829 : n ≤ 2829
  · exact interval_prime (p := 2777) (d := 52) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2872 : n ≤ 2872
  · exact interval_prime (p := 2819) (d := 53) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2914 : n ≤ 2914
  · exact interval_prime (p := 2861) (d := 53) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h2962 : n ≤ 2962
  · exact interval_prime (p := 2909) (d := 53) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3017 : n ≤ 3017
  · exact interval_prime (p := 2963) (d := 54) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3065 : n ≤ 3065
  · exact interval_prime (p := 3011) (d := 54) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3116 : n ≤ 3116
  · exact interval_prime (p := 3061) (d := 55) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3164 : n ≤ 3164
  · exact interval_prime (p := 3109) (d := 55) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3219 : n ≤ 3219
  · exact interval_prime (p := 3163) (d := 56) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 3217) (d := 56) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_3274 (n : ℕ) (hlo : 3274 ≤ n) (hhi : n ≤ 3943) : covered n := by
  by_cases h3328 : n ≤ 3328
  · exact interval_prime (p := 3271) (d := 57) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3386 : n ≤ 3386
  · exact interval_prime (p := 3329) (d := 57) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3431 : n ≤ 3431
  · exact interval_prime (p := 3373) (d := 58) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3471 : n ≤ 3471
  · exact interval_prime (p := 3413) (d := 58) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3527 : n ≤ 3527
  · exact interval_prime (p := 3469) (d := 58) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3586 : n ≤ 3586
  · exact interval_prime (p := 3527) (d := 59) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3642 : n ≤ 3642
  · exact interval_prime (p := 3583) (d := 59) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3703 : n ≤ 3703
  · exact interval_prime (p := 3643) (d := 60) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3761 : n ≤ 3761
  · exact interval_prime (p := 3701) (d := 60) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3822 : n ≤ 3822
  · exact interval_prime (p := 3761) (d := 61) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h3884 : n ≤ 3884
  · exact interval_prime (p := 3823) (d := 61) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 3881) (d := 62) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_3944 (n : ℕ) (hlo : 3944 ≤ n) (hhi : n ≤ 4658) : covered n := by
  by_cases h4005 : n ≤ 4005
  · exact interval_prime (p := 3943) (d := 62) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4066 : n ≤ 4066
  · exact interval_prime (p := 4003) (d := 63) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4120 : n ≤ 4120
  · exact interval_prime (p := 4057) (d := 63) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4175 : n ≤ 4175
  · exact interval_prime (p := 4111) (d := 64) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4223 : n ≤ 4223
  · exact interval_prime (p := 4159) (d := 64) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4283 : n ≤ 4283
  · exact interval_prime (p := 4219) (d := 64) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4348 : n ≤ 4348
  · exact interval_prime (p := 4283) (d := 65) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4414 : n ≤ 4414
  · exact interval_prime (p := 4349) (d := 65) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4475 : n ≤ 4475
  · exact interval_prime (p := 4409) (d := 66) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4529 : n ≤ 4529
  · exact interval_prime (p := 4463) (d := 66) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4590 : n ≤ 4590
  · exact interval_prime (p := 4523) (d := 67) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 4591) (d := 67) (by norm_num) (by omega) (by omega) (by decide)

private theorem span_4659 (n : ℕ) (hlo : 4659 ≤ n) (hhi : n ≤ 5000) : covered n := by
  by_cases h4725 : n ≤ 4725
  · exact interval_prime (p := 4657) (d := 68) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4791 : n ≤ 4791
  · exact interval_prime (p := 4723) (d := 68) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4858 : n ≤ 4858
  · exact interval_prime (p := 4789) (d := 69) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4900 : n ≤ 4900
  · exact interval_prime (p := 4831) (d := 69) (by norm_num) (by omega) (by omega) (by decide)
  by_cases h4958 : n ≤ 4958
  · exact interval_prime (p := 4889) (d := 69) (by norm_num) (by omega) (by omega) (by decide)
  exact interval_prime (p := 4957) (d := 70) (by norm_num) (by omega) (by omega) (by decide)

private theorem finite_range_proof (n : ℕ) (hl : 126 < n) (hh : n ≤ 5000) : covered n := by
  by_cases h256 : n ≤ 256
  · exact span_127 n (by omega) h256
  by_cases h441 : n ≤ 441
  · exact span_257 n (by omega) h441
  by_cases h703 : n ≤ 703
  · exact span_442 n (by omega) h703
  by_cases h1002 : n ≤ 1002
  · exact span_704 n (by omega) h1002
  by_cases h1355 : n ≤ 1355
  · exact span_1003 n (by omega) h1355
  by_cases h1738 : n ≤ 1738
  · exact span_1356 n (by omega) h1738
  by_cases h2199 : n ≤ 2199
  · exact span_1739 n (by omega) h2199
  by_cases h2684 : n ≤ 2684
  · exact span_2200 n (by omega) h2684
  by_cases h3273 : n ≤ 3273
  · exact span_2685 n (by omega) h3273
  by_cases h3943 : n ≤ 3943
  · exact span_3274 n (by omega) h3943
  by_cases h4658 : n ≤ 4658
  · exact span_3944 n (by omega) h4658
  exact span_4659 n (by omega) hh

end OMA.S_oeis_a189024

theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := OMA.S_oeis_a189024.finite_range_proof
