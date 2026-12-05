import OMAReductions.R_oeis_a337121_R1

/-!
# Step H1 of reduction R1 for `oeis-a337121`

For `4 <= n <= 100` the count `a n` of admissible pairs is positive: for each `n` in the range a single
explicit pair `(p1, p2)` is exhibited, chosen with the smallest available difference so that
`M (p1 - p2)` stays cheap. `pr (n+1) = nextPrime (pr n)` holds by `rfl`, so the prime table is walked one
`nextPrime` step at a time instead of restarting the search for every `n`. The pairs come from a direct
search over the definition of `a`.
-/

open OMA.S_oeis_a337121

private lemma a_pos_of {n p1 p2 : ℕ} (h1 : p1 < pr n) (h2 : p2 < pr n)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hn1 : p1 ≠ 2) (hn2 : p2 ≠ 2) (hlt : p2 < p1)
    (hM : p2 < p1 + M (p1 - p2)) (heq : p1 + p2 = pr n + M (p1 - p2)) : 0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
  · exact ⟨hp1, hp2, hn1, hn2, hlt, hM, heq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  have hp4 : pr 4 = 7 := by decide
  have hp5 : pr 5 = 11 := by rw [show pr 5 = nextPrime (pr 4) from rfl, hp4]; decide
  have hp6 : pr 6 = 13 := by rw [show pr 6 = nextPrime (pr 5) from rfl, hp5]; decide
  have hp7 : pr 7 = 17 := by rw [show pr 7 = nextPrime (pr 6) from rfl, hp6]; decide
  have hp8 : pr 8 = 19 := by rw [show pr 8 = nextPrime (pr 7) from rfl, hp7]; decide
  have hp9 : pr 9 = 23 := by rw [show pr 9 = nextPrime (pr 8) from rfl, hp8]; decide
  have hp10 : pr 10 = 29 := by rw [show pr 10 = nextPrime (pr 9) from rfl, hp9]; decide
  have hp11 : pr 11 = 31 := by rw [show pr 11 = nextPrime (pr 10) from rfl, hp10]; decide
  have hp12 : pr 12 = 37 := by rw [show pr 12 = nextPrime (pr 11) from rfl, hp11]; decide
  have hp13 : pr 13 = 41 := by rw [show pr 13 = nextPrime (pr 12) from rfl, hp12]; decide
  have hp14 : pr 14 = 43 := by rw [show pr 14 = nextPrime (pr 13) from rfl, hp13]; decide
  have hp15 : pr 15 = 47 := by rw [show pr 15 = nextPrime (pr 14) from rfl, hp14]; decide
  have hp16 : pr 16 = 53 := by rw [show pr 16 = nextPrime (pr 15) from rfl, hp15]; decide
  have hp17 : pr 17 = 59 := by rw [show pr 17 = nextPrime (pr 16) from rfl, hp16]; decide
  have hp18 : pr 18 = 61 := by rw [show pr 18 = nextPrime (pr 17) from rfl, hp17]; decide
  have hp19 : pr 19 = 67 := by rw [show pr 19 = nextPrime (pr 18) from rfl, hp18]; decide
  have hp20 : pr 20 = 71 := by rw [show pr 20 = nextPrime (pr 19) from rfl, hp19]; decide
  have hp21 : pr 21 = 73 := by rw [show pr 21 = nextPrime (pr 20) from rfl, hp20]; decide
  have hp22 : pr 22 = 79 := by rw [show pr 22 = nextPrime (pr 21) from rfl, hp21]; decide
  have hp23 : pr 23 = 83 := by rw [show pr 23 = nextPrime (pr 22) from rfl, hp22]; decide
  have hp24 : pr 24 = 89 := by rw [show pr 24 = nextPrime (pr 23) from rfl, hp23]; decide
  have hp25 : pr 25 = 97 := by rw [show pr 25 = nextPrime (pr 24) from rfl, hp24]; decide
  have hp26 : pr 26 = 101 := by rw [show pr 26 = nextPrime (pr 25) from rfl, hp25]; decide
  have hp27 : pr 27 = 103 := by rw [show pr 27 = nextPrime (pr 26) from rfl, hp26]; decide
  have hp28 : pr 28 = 107 := by rw [show pr 28 = nextPrime (pr 27) from rfl, hp27]; decide
  have hp29 : pr 29 = 109 := by rw [show pr 29 = nextPrime (pr 28) from rfl, hp28]; decide
  have hp30 : pr 30 = 113 := by rw [show pr 30 = nextPrime (pr 29) from rfl, hp29]; decide
  have hp31 : pr 31 = 127 := by rw [show pr 31 = nextPrime (pr 30) from rfl, hp30]; decide
  have hp32 : pr 32 = 131 := by rw [show pr 32 = nextPrime (pr 31) from rfl, hp31]; decide
  have hp33 : pr 33 = 137 := by rw [show pr 33 = nextPrime (pr 32) from rfl, hp32]; decide
  have hp34 : pr 34 = 139 := by rw [show pr 34 = nextPrime (pr 33) from rfl, hp33]; decide
  have hp35 : pr 35 = 149 := by rw [show pr 35 = nextPrime (pr 34) from rfl, hp34]; decide
  have hp36 : pr 36 = 151 := by rw [show pr 36 = nextPrime (pr 35) from rfl, hp35]; decide
  have hp37 : pr 37 = 157 := by rw [show pr 37 = nextPrime (pr 36) from rfl, hp36]; decide
  have hp38 : pr 38 = 163 := by rw [show pr 38 = nextPrime (pr 37) from rfl, hp37]; decide
  have hp39 : pr 39 = 167 := by rw [show pr 39 = nextPrime (pr 38) from rfl, hp38]; decide
  have hp40 : pr 40 = 173 := by rw [show pr 40 = nextPrime (pr 39) from rfl, hp39]; decide
  have hp41 : pr 41 = 179 := by rw [show pr 41 = nextPrime (pr 40) from rfl, hp40]; decide
  have hp42 : pr 42 = 181 := by rw [show pr 42 = nextPrime (pr 41) from rfl, hp41]; decide
  have hp43 : pr 43 = 191 := by rw [show pr 43 = nextPrime (pr 42) from rfl, hp42]; decide
  have hp44 : pr 44 = 193 := by rw [show pr 44 = nextPrime (pr 43) from rfl, hp43]; decide
  have hp45 : pr 45 = 197 := by rw [show pr 45 = nextPrime (pr 44) from rfl, hp44]; decide
  have hp46 : pr 46 = 199 := by rw [show pr 46 = nextPrime (pr 45) from rfl, hp45]; decide
  have hp47 : pr 47 = 211 := by rw [show pr 47 = nextPrime (pr 46) from rfl, hp46]; decide
  have hp48 : pr 48 = 223 := by rw [show pr 48 = nextPrime (pr 47) from rfl, hp47]; decide
  have hp49 : pr 49 = 227 := by rw [show pr 49 = nextPrime (pr 48) from rfl, hp48]; decide
  have hp50 : pr 50 = 229 := by rw [show pr 50 = nextPrime (pr 49) from rfl, hp49]; decide
  have hp51 : pr 51 = 233 := by rw [show pr 51 = nextPrime (pr 50) from rfl, hp50]; decide
  have hp52 : pr 52 = 239 := by rw [show pr 52 = nextPrime (pr 51) from rfl, hp51]; decide
  have hp53 : pr 53 = 241 := by rw [show pr 53 = nextPrime (pr 52) from rfl, hp52]; decide
  have hp54 : pr 54 = 251 := by rw [show pr 54 = nextPrime (pr 53) from rfl, hp53]; decide
  have hp55 : pr 55 = 257 := by rw [show pr 55 = nextPrime (pr 54) from rfl, hp54]; decide
  have hp56 : pr 56 = 263 := by rw [show pr 56 = nextPrime (pr 55) from rfl, hp55]; decide
  have hp57 : pr 57 = 269 := by rw [show pr 57 = nextPrime (pr 56) from rfl, hp56]; decide
  have hp58 : pr 58 = 271 := by rw [show pr 58 = nextPrime (pr 57) from rfl, hp57]; decide
  have hp59 : pr 59 = 277 := by rw [show pr 59 = nextPrime (pr 58) from rfl, hp58]; decide
  have hp60 : pr 60 = 281 := by rw [show pr 60 = nextPrime (pr 59) from rfl, hp59]; decide
  have hp61 : pr 61 = 283 := by rw [show pr 61 = nextPrime (pr 60) from rfl, hp60]; decide
  have hp62 : pr 62 = 293 := by rw [show pr 62 = nextPrime (pr 61) from rfl, hp61]; decide
  have hp63 : pr 63 = 307 := by rw [show pr 63 = nextPrime (pr 62) from rfl, hp62]; decide
  have hp64 : pr 64 = 311 := by rw [show pr 64 = nextPrime (pr 63) from rfl, hp63]; decide
  have hp65 : pr 65 = 313 := by rw [show pr 65 = nextPrime (pr 64) from rfl, hp64]; decide
  have hp66 : pr 66 = 317 := by rw [show pr 66 = nextPrime (pr 65) from rfl, hp65]; decide
  have hp67 : pr 67 = 331 := by rw [show pr 67 = nextPrime (pr 66) from rfl, hp66]; decide
  have hp68 : pr 68 = 337 := by rw [show pr 68 = nextPrime (pr 67) from rfl, hp67]; decide
  have hp69 : pr 69 = 347 := by rw [show pr 69 = nextPrime (pr 68) from rfl, hp68]; decide
  have hp70 : pr 70 = 349 := by rw [show pr 70 = nextPrime (pr 69) from rfl, hp69]; decide
  have hp71 : pr 71 = 353 := by rw [show pr 71 = nextPrime (pr 70) from rfl, hp70]; decide
  have hp72 : pr 72 = 359 := by rw [show pr 72 = nextPrime (pr 71) from rfl, hp71]; decide
  have hp73 : pr 73 = 367 := by rw [show pr 73 = nextPrime (pr 72) from rfl, hp72]; decide
  have hp74 : pr 74 = 373 := by rw [show pr 74 = nextPrime (pr 73) from rfl, hp73]; decide
  have hp75 : pr 75 = 379 := by rw [show pr 75 = nextPrime (pr 74) from rfl, hp74]; decide
  have hp76 : pr 76 = 383 := by rw [show pr 76 = nextPrime (pr 75) from rfl, hp75]; decide
  have hp77 : pr 77 = 389 := by rw [show pr 77 = nextPrime (pr 76) from rfl, hp76]; decide
  have hp78 : pr 78 = 397 := by rw [show pr 78 = nextPrime (pr 77) from rfl, hp77]; decide
  have hp79 : pr 79 = 401 := by rw [show pr 79 = nextPrime (pr 78) from rfl, hp78]; decide
  have hp80 : pr 80 = 409 := by rw [show pr 80 = nextPrime (pr 79) from rfl, hp79]; decide
  have hp81 : pr 81 = 419 := by rw [show pr 81 = nextPrime (pr 80) from rfl, hp80]; decide
  have hp82 : pr 82 = 421 := by rw [show pr 82 = nextPrime (pr 81) from rfl, hp81]; decide
  have hp83 : pr 83 = 431 := by rw [show pr 83 = nextPrime (pr 82) from rfl, hp82]; decide
  have hp84 : pr 84 = 433 := by rw [show pr 84 = nextPrime (pr 83) from rfl, hp83]; decide
  have hp85 : pr 85 = 439 := by rw [show pr 85 = nextPrime (pr 84) from rfl, hp84]; decide
  have hp86 : pr 86 = 443 := by rw [show pr 86 = nextPrime (pr 85) from rfl, hp85]; decide
  have hp87 : pr 87 = 449 := by rw [show pr 87 = nextPrime (pr 86) from rfl, hp86]; decide
  have hp88 : pr 88 = 457 := by rw [show pr 88 = nextPrime (pr 87) from rfl, hp87]; decide
  have hp89 : pr 89 = 461 := by rw [show pr 89 = nextPrime (pr 88) from rfl, hp88]; decide
  have hp90 : pr 90 = 463 := by rw [show pr 90 = nextPrime (pr 89) from rfl, hp89]; decide
  have hp91 : pr 91 = 467 := by rw [show pr 91 = nextPrime (pr 90) from rfl, hp90]; decide
  have hp92 : pr 92 = 479 := by rw [show pr 92 = nextPrime (pr 91) from rfl, hp91]; decide
  have hp93 : pr 93 = 487 := by rw [show pr 93 = nextPrime (pr 92) from rfl, hp92]; decide
  have hp94 : pr 94 = 491 := by rw [show pr 94 = nextPrime (pr 93) from rfl, hp93]; decide
  have hp95 : pr 95 = 499 := by rw [show pr 95 = nextPrime (pr 94) from rfl, hp94]; decide
  have hp96 : pr 96 = 503 := by rw [show pr 96 = nextPrime (pr 95) from rfl, hp95]; decide
  have hp97 : pr 97 = 509 := by rw [show pr 97 = nextPrime (pr 96) from rfl, hp96]; decide
  have hp98 : pr 98 = 521 := by rw [show pr 98 = nextPrime (pr 97) from rfl, hp97]; decide
  have hp99 : pr 99 = 523 := by rw [show pr 99 = nextPrime (pr 98) from rfl, hp98]; decide
  have hp100 : pr 100 = 541 := by rw [show pr 100 = nextPrime (pr 99) from rfl, hp99]; decide
  intro n h4 h100
  interval_cases n
  · exact a_pos_of (n := 4) (p1 := 5) (p2 := 3) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp4, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 5) (p1 := 7) (p2 := 5) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp5, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 6) (p1 := 11) (p2 := 5) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp6, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 7) (p1 := 11) (p2 := 7) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp7, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 8) (p1 := 17) (p2 := 7) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp8, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 9) (p1 := 13) (p2 := 11) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp9, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 10) (p1 := 17) (p2 := 13) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp10, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 11) (p1 := 23) (p2 := 13) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp11, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 12) (p1 := 23) (p2 := 17) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp12, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 13) (p1 := 23) (p2 := 19) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp13, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 14) (p1 := 29) (p2 := 19) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp14, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 15) (p1 := 31) (p2 := 19) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp15, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 16) (p1 := 31) (p2 := 23) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp16, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 17) (p1 := 31) (p2 := 29) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp17, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 18) (p1 := 41) (p2 := 23) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp18, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 19) (p1 := 41) (p2 := 31) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp19, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 20) (p1 := 43) (p2 := 31) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp20, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 21) (p1 := 47) (p2 := 29) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp21, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 22) (p1 := 47) (p2 := 37) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp22, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 23) (p1 := 43) (p2 := 41) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp23, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 24) (p1 := 47) (p2 := 43) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp24, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 25) (p1 := 53) (p2 := 47) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp25, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 26) (p1 := 61) (p2 := 47) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp26, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 27) (p1 := 59) (p2 := 47) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp27, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 28) (p1 := 67) (p2 := 43) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp28, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 29) (p1 := 59) (p2 := 53) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp29, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 30) (p1 := 61) (p2 := 53) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp30, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 31) (p1 := 71) (p2 := 61) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp31, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 32) (p1 := 73) (p2 := 61) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp32, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 33) (p1 := 71) (p2 := 67) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp33, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 34) (p1 := 83) (p2 := 59) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp34, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 35) (p1 := 79) (p2 := 73) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp35, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 36) (p1 := 83) (p2 := 73) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp36, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 37) (p1 := 89) (p2 := 71) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp37, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 38) (p1 := 89) (p2 := 79) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp38, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 39) (p1 := 97) (p2 := 73) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp39, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 40) (p1 := 97) (p2 := 83) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp40, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 41) (p1 := 103) (p2 := 79) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp41, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 42) (p1 := 101) (p2 := 83) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp42, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 43) (p1 := 113) (p2 := 83) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp43, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 44) (p1 := 107) (p2 := 89) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp44, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 45) (p1 := 101) (p2 := 97) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp45, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 46) (p1 := 107) (p2 := 97) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp46, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 47) (p1 := 113) (p2 := 103) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp47, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 48) (p1 := 137) (p2 := 103) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp48, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 49) (p1 := 127) (p2 := 103) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp49, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 50) (p1 := 127) (p2 := 107) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp50, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 51) (p1 := 127) (p2 := 113) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp51, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 52) (p1 := 139) (p2 := 113) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp52, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 53) (p1 := 131) (p2 := 113) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp53, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 54) (p1 := 151) (p2 := 103) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp54, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 55) (p1 := 131) (p2 := 127) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp55, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 56) (p1 := 139) (p2 := 127) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp56, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 57) (p1 := 139) (p2 := 131) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp57, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 58) (p1 := 163) (p2 := 113) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp58, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 59) (p1 := 149) (p2 := 131) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp59, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 60) (p1 := 151) (p2 := 137) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp60, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 61) (p1 := 149) (p2 := 139) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp61, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 62) (p1 := 157) (p2 := 139) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp62, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 63) (p1 := 173) (p2 := 137) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp63, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 64) (p1 := 163) (p2 := 151) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp64, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 65) (p1 := 167) (p2 := 149) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp65, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 66) (p1 := 163) (p2 := 157) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp66, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 67) (p1 := 173) (p2 := 163) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp67, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 68) (p1 := 173) (p2 := 167) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp68, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 69) (p1 := 193) (p2 := 167) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp69, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 70) (p1 := 179) (p2 := 173) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp70, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 71) (p1 := 181) (p2 := 173) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp71, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 72) (p1 := 181) (p2 := 179) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp72, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 73) (p1 := 191) (p2 := 181) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp73, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 74) (p1 := 197) (p2 := 179) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp74, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 75) (p1 := 239) (p2 := 151) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp75, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 76) (p1 := 193) (p2 := 191) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp76, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 77) (p1 := 197) (p2 := 193) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp77, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 78) (p1 := 211) (p2 := 191) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp78, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 79) (p1 := 211) (p2 := 197) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp79, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 80) (p1 := 239) (p2 := 193) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp80, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 81) (p1 := 223) (p2 := 199) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp81, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 82) (p1 := 233) (p2 := 193) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp82, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 83) (p1 := 223) (p2 := 211) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp83, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 84) (p1 := 233) (p2 := 211) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp84, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 85) (p1 := 281) (p2 := 199) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp85, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 86) (p1 := 239) (p2 := 211) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp86, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 87) (p1 := 227) (p2 := 223) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp87, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 88) (p1 := 233) (p2 := 227) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp88, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 89) (p1 := 233) (p2 := 229) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp89, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 90) (p1 := 239) (p2 := 229) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp90, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 91) (p1 := 241) (p2 := 229) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp91, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 92) (p1 := 241) (p2 := 239) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp92, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 93) (p1 := 251) (p2 := 241) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp93, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 94) (p1 := 263) (p2 := 233) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp94, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 95) (p1 := 263) (p2 := 239) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp95, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 96) (p1 := 269) (p2 := 241) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp96, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 97) (p1 := 271) (p2 := 239) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp97, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 98) (p1 := 271) (p2 := 257) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp98, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 99) (p1 := 269) (p2 := 257) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp99, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
  · exact a_pos_of (n := 100) (p1 := 281) (p2 := 263) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
      (by rw [hp100, M, Nat.primeFactors_eq_to_filter_divisors_prime]; decide)
