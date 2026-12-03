import OMAReductions.R_oeis_a235644_R1
import Mathlib.Tactic.NormNum.Prime

/-!
# Two twin prime pairs for the first 500 square arguments

For each n, give the smaller prime in each of two twin pairs. Their checked
sum is p + q + 2 = 18 * n^2, so the first lesser prime belongs to the filter
in `OMA.S_oeis_a235644.a (3 * n^2)`. Primality is checked in Lean. Each prime
that occurs in more than one row has a single reusable primality proof.
-/

namespace OMA.OeisA235644Finite

open OMA.S_oeis_a235644

private theorem ofWitness (n p q : ℕ) (hp : p.Prime) (hp₂ : (p + 2).Prime)
    (hq : q.Prime) (hq₂ : (q + 2).Prime) (horder : p ≤ q)
    (hsum : p + q + 2 = 18 * n ^ 2) : 1 ≤ a (3 * n ^ 2) := by
  have htotal : p + q + 2 = 6 * (3 * n ^ 2) := by omega
  have hpRange : p < 6 * (3 * n ^ 2) := by omega
  have hqEq : 6 * (3 * n ^ 2) - 2 - p = q := by omega
  have hq₂Eq : 6 * (3 * n ^ 2) - p = q + 2 := by omega
  unfold a
  apply Finset.one_le_card.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpRange, ?_⟩⟩
  refine ⟨by omega, hp, hp₂, ?_, ?_⟩
  · rwa [hqEq]
  · rwa [hq₂Eq]

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1051 : Nat.Prime 1051 := by norm_num
private theorem prime_1229 : Nat.Prime 1229 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1277 : Nat.Prime 1277 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
private theorem prime_1291 : Nat.Prime 1291 := by norm_num
private theorem prime_1319 : Nat.Prime 1319 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1453 : Nat.Prime 1453 := by norm_num
private theorem prime_1487 : Nat.Prime 1487 := by norm_num
private theorem prime_1489 : Nat.Prime 1489 := by norm_num
private theorem prime_1619 : Nat.Prime 1619 := by norm_num
private theorem prime_1621 : Nat.Prime 1621 := by norm_num
private theorem prime_1949 : Nat.Prime 1949 := by norm_num
private theorem prime_1951 : Nat.Prime 1951 := by norm_num
private theorem prime_2267 : Nat.Prime 2267 := by norm_num
private theorem prime_2269 : Nat.Prime 2269 := by norm_num
private theorem prime_2999 : Nat.Prime 2999 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_4721 : Nat.Prime 4721 := by norm_num
private theorem prime_4723 : Nat.Prime 4723 := by norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_01 (n : ℕ) (hlo : 1 ≤ n)
    (hhi : n ≤ 25) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 1 5 11
      prime_5 prime_7 prime_11 prime_13 (by decide) (by decide)
  · exact ofWitness 2 11 59
      prime_11 prime_13 prime_59 prime_61 (by decide) (by decide)
  · exact ofWitness 3 11 149
      prime_11 prime_13 prime_149 prime_151 (by decide) (by decide)
  · exact ofWitness 4 5 281
      prime_5 prime_7 prime_281 prime_283 (by decide) (by decide)
  · exact ofWitness 5 17 431
      prime_17 prime_19 prime_431 prime_433 (by decide) (by decide)
  · exact ofWitness 6 5 641
      prime_5 prime_7 prime_641 prime_643 (by decide) (by decide)
  · exact ofWitness 7 59 821
      prime_59 prime_61 prime_821 prime_823 (by decide) (by decide)
  · exact ofWitness 8 59 1091
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 9 5 1451
      prime_5 prime_7 prime_1451 prime_1453 (by decide) (by decide)
  · exact ofWitness 10 11 1787
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 11 149 2027
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 12 41 2549
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 13 41 2999
      prime_41 prime_43 prime_2999 prime_3001 (by decide) (by decide)
  · exact ofWitness 14 59 3467
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 15 29 4019
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 16 59 4547
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 17 101 5099
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 18 179 5651
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 19 137 6359
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 20 71 7127
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 21 59 7877
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 22 281 8429
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 23 59 9461
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 24 227 10139
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 25 179 11069
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_02 (n : ℕ) (hlo : 26 ≤ n)
    (hhi : n ≤ 50) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 26 5 12161
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 27 881 12239
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 28 29 14081
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 29 269 14867
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 30 11 16187
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 31 5 17291
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 32 179 18251
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 33 59 19541
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 34 59 20747
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 35 11 22037
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 36 269 23057
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 37 269 24371
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 38 59 25931
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 39 137 27239
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 40 137 28661
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 41 857 29399
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 42 29 31721
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 43 101 33179
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 44 5 34841
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 45 107 36341
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 46 1619 36467
      prime_1619 prime_1621 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 47 419 39341
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 48 59 41411
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 49 809 42407
      prime_809 prime_811 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 50 227 44771
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_03 (n : ℕ) (hlo : 51 ≤ n)
    (hhi : n ≤ 75) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 51 137 46679
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 52 191 48479
      prime_191 prime_193 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 53 11 50549
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 54 197 52289
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 55 29 54419
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 56 179 56267
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 57 29 58451
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 58 461 60089
      prime_461 prime_463 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 59 1277 61379
      prime_1277 prime_1279 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 60 17 64781
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 61 29 66947
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 62 41 69149
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 63 29 71411
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 64 857 72869
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 65 59 75989
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 66 269 78137
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 67 311 80489
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 68 11 83219
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 69 29 85667
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 70 197 88001
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 71 59 90677
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 72 29 93281
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 73 1481 94439
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 74 5 98561
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 75 41 101207
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_04 (n : ℕ) (hlo : 76 ≤ n)
    (hhi : n ≤ 100) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 76 1289 102677
      prime_1289 prime_1291 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 77 59 106661
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 78 41 109469
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 79 269 112067
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 80 179 115019
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 81 107 117989
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 82 11 121019
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 83 269 123731
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 84 149 126857
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 85 419 129629
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 86 179 132947
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 87 521 135719
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 88 191 139199
      prime_191 prime_193 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 89 419 142157
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 90 41 145757
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 91 197 148859
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 92 269 152081
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 93 101 155579
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 94 1277 157769
      prime_1277 prime_1279 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 95 59 162389
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 96 179 165707
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 97 41 169319
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 98 431 172439
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 99 659 175757
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 100 101 179897
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_05 (n : ℕ) (hlo : 101 ≤ n)
    (hhi : n ≤ 125) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 101 107 183509
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 102 1451 185819
      prime_1451 prime_1453 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 103 71 190889
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 104 5 194681
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 105 11 198437
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 106 419 201827
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 107 419 205661
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 108 1019 208931
      prime_1019 prime_1021 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 109 569 213287
      prime_569 prime_571 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 110 239 217559
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 111 59 221717
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 112 11 225779
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 113 71 229769
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 114 5 233921
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 115 11 238037
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 116 149 242057
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 117 269 246131
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 118 659 249971
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 119 617 254279
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 120 41 259157
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 121 17 263519
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 122 11 267899
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 123 311 272009
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 124 179 276587
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 125 59 281189
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_06 (n : ℕ) (hlo : 126 ≤ n)
    (hhi : n ≤ 150) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 126 59 285707
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 127 281 290039
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 128 599 294311
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 129 59 299477
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 130 821 303377
      prime_821 prime_823 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 131 1949 306947
      prime_1949 prime_1951 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 132 1049 312581
      prime_1049 prime_1051 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 133 101 318299
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 134 617 322589
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 135 179 327869
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 136 1019 331907
      prime_1019 prime_1021 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 137 1619 336221
      prime_1619 prime_1621 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 138 419 342371
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 139 5 347771
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 140 59 352739
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 141 197 357659
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 142 521 362429
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 143 431 367649
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 144 17 373229
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 145 1277 377171
      prime_1277 prime_1279 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 146 5 383681
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 147 29 388931
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 148 1289 392981
      prime_1289 prime_1291 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 149 227 399389
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 150 17 404981
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_07 (n : ℕ) (hlo : 151 ≤ n)
    (hhi : n ≤ 175) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 151 5 410411
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 152 71 415799
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 153 239 421121
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 154 149 426737
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 155 59 432389
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 156 659 437387
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 157 521 443159
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 158 149 449201
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 159 137 454919
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 160 1151 459647
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 161 2267 464309
      prime_2267 prime_2269 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 162 59 472331
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 163 71 478169
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 164 1229 482897
      prime_1229 prime_1231 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 165 17 490031
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 166 179 495827
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 167 659 501341
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 168 11 508019
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 169 17 514079
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 170 179 520019
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 171 179 526157
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 172 59 532451
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 173 11 538709
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 174 5 544961
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 175 17 551231
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_08 (n : ℕ) (hlo : 176 ≤ n)
    (hhi : n ≤ 200) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 176 197 557369
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 177 419 563501
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 178 269 570041
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 179 1487 575249
      prime_1487 prime_1489 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 180 29 583169
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 181 1049 588647
      prime_1049 prime_1051 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 182 149 596081
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 183 659 602141
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 184 419 608987
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 185 1487 614561
      prime_1487 prime_1489 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 186 107 622619
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 187 59 629381
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 188 461 635729
      prime_461 prime_463 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 189 107 642869
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 190 29 649769
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 191 59 656597
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 192 11 663539
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 193 431 670049
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 194 137 677309
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 195 101 684347
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 196 599 690887
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 197 311 698249
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 198 179 705491
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 199 1319 711497
      prime_1319 prime_1321 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 200 431 719567
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_09 (n : ℕ) (hlo : 201 ≤ n)
    (hhi : n ≤ 225) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 201 59 727157
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 202 41 734429
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 203 269 741491
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 204 5 749081
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 205 29 756419
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 206 227 763619
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 207 101 771179
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 208 239 778511
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 209 197 786059
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 210 11 793787
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 211 857 800519
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 212 311 808679
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 213 821 815819
      prime_821 prime_823 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 214 137 824189
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 215 137 831911
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 216 197 839609
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 217 1619 845981
      prime_1619 prime_1621 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 218 2141 853289
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 219 1319 861977
      prime_1319 prime_1321 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 220 269 870929
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 221 149 878987
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 222 641 886469
      prime_641 prime_643 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 223 71 895049
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 224 569 902597
      prime_569 prime_571 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 225 17 911231
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_10 (n : ℕ) (hlo : 226 ≤ n)
    (hhi : n ≤ 250) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 226 17 919349
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 227 2711 924809
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 228 59 935651
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 229 137 943799
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 230 617 951581
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 231 1019 959477
      prime_1019 prime_1021 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 232 101 968729
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 233 179 977021
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 234 1487 984119
      prime_1487 prime_1489 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 235 227 993821
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 236 179 1002347
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 237 59 1010981
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 238 59 1019531
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 239 419 1027757
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 240 41 1036757
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 241 149 1045307
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 242 569 1053581
      prime_569 prime_571 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 243 11 1062869
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 244 5 1071641
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 245 179 1080269
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 246 617 1088669
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 247 269 1097891
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 248 5639 1101431
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 249 569 1115447
      prime_569 prime_571 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 250 3167 1121831
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_11 (n : ℕ) (hlo : 251 ≤ n)
    (hhi : n ≤ 275) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 251 659 1133357
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 252 101 1142969
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 253 41 1152119
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 254 1949 1159337
      prime_1949 prime_1951 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 255 311 1170137
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 256 227 1179419
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 257 41 1188839
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 258 101 1198049
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 259 17 1207439
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 260 197 1216601
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 261 179 1225997
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 262 4721 1230869
      prime_4721 prime_4723 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 263 431 1244609
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 264 59 1254467
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 265 101 1263947
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 266 197 1273409
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 267 29 1283171
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 268 239 1292591
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 269 5 1302491
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 270 11 1312187
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 271 179 1321757
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 272 461 1331249
      prime_461 prime_463 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 273 29 1341491
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 274 197 1351169
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 275 197 1361051
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_12 (n : ℕ) (hlo : 276 ≤ n)
    (hhi : n ≤ 300) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 276 347 1370819
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 277 11 1381109
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 278 29 1391081
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 279 197 1400939
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 280 17 1411181
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 281 5 1421291
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 282 239 1431191
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 283 11 1441589
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 284 1319 1450487
      prime_1319 prime_1321 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 285 11 1462037
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 286 419 1471907
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 287 59 1482581
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 288 3461 1489529
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 289 5 1503371
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 290 59 1513739
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 291 179 1524077
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 292 599 1534151
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 293 41 1545239
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 294 29 1555817
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 295 239 1566209
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 296 197 1576889
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 297 809 1586951
      prime_809 prime_811 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 298 4931 1593539
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 299 2969 1606247
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 300 311 1619687
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_13 (n : ℕ) (hlo : 301 ≤ n)
    (hhi : n ≤ 325) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 301 197 1630619
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 302 311 1641359
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 303 71 1652489
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 304 107 1663379
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 305 179 1674269
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 306 5 1685441
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 307 59 1696421
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 308 29 1707521
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 309 2267 1716389
      prime_2267 prime_2269 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 310 41 1729757
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 311 857 1740119
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 312 179 1752011
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 313 11 1763429
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 314 29 1774697
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 315 197 1785851
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 316 29 1797377
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 317 311 1808489
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 318 521 1819709
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 319 17 1831679
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 320 59 1843139
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 321 2309 1852427
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 322 29 1866281
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 323 419 1877501
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 324 179 1889387
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 325 641 1900607
      prime_641 prime_643 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_14 (n : ℕ) (hlo : 326 ≤ n)
    (hhi : n ≤ 350) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 326 17 1912949
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 327 71 1924649
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 328 2729 1933781
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 329 107 1948229
      prime_107 prime_109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 330 881 1959317
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 331 617 1971479
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 332 101 1983929
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 333 11 1995989
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 334 137 2007869
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 335 281 2019767
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 336 17 2032109
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 337 521 2043719
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 338 311 2056079
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 339 857 2067719
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 340 347 2080451
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 341 59 2092997
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 342 281 2105069
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 343 29 2117651
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 344 197 2129849
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 345 197 2142251
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 346 347 2154539
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 347 101 2167259
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 348 1229 2178641
      prime_1229 prime_1231 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 349 2339 2190077
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 350 1031 2203967
      prime_1031 prime_1033 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_15 (n : ℕ) (hlo : 351 ≤ n)
    (hhi : n ≤ 375) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 351 617 2216999
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 352 881 2229389
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 353 11 2242949
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 354 137 2255549
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 355 179 2268269
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 356 17 2281229
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 357 29 2294051
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 358 311 2306639
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 359 1049 2318807
      prime_1049 prime_1051 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 360 137 2332661
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 361 2999 2342777
      prime_2999 prime_3001 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 362 11 2358779
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 363 4721 2367119
      prime_4721 prime_4723 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 364 347 2384579
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 365 101 2397947
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 366 179 2411027
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 367 311 2424089
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 368 1019 2436611
      prime_1019 prime_1021 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 369 347 2450549
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 370 2801 2461397
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 371 227 2477309
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 372 101 2490809
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 373 311 2504009
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 374 2237 2515529
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 375 149 2531099
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_16 (n : ℕ) (hlo : 376 ≤ n)
    (hhi : n ≤ 400) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 376 137 2544629
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 377 71 2558249
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 378 179 2571731
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 379 29 2585507
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 380 11 2599187
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 381 17 2612879
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 382 821 2625809
      prime_821 prime_823 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 383 431 2639969
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 384 239 2653967
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 385 101 2667947
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 386 1049 2680877
      prime_1049 prime_1051 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 387 431 2695409
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 388 191 2709599
      prime_191 prime_193 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 389 17 2723759
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 390 311 2737487
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 391 1697 2750159
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 392 1049 2764901
      prime_1049 prime_1051 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 393 311 2779769
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 394 5 2794241
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 395 521 2807927
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 396 857 2821829
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 397 881 2836079
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 398 101 2851169
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 399 29 2865587
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 400 197 2879801
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_17 (n : ℕ) (hlo : 401 ≤ n)
    (hhi : n ≤ 425) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 401 347 2894069
      prime_347 prime_349 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 402 149 2908721
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 403 149 2923211
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 404 617 2937269
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 405 71 2952377
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 406 239 2966807
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 407 281 2981399
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 408 11 2996339
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 409 5 3011051
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 410 59 3025739
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 411 659 3039917
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 412 71 3055319
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 413 311 3069929
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 414 197 3084929
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 415 1301 3098747
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 416 137 3114869
      prime_137 prime_139 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 417 311 3129689
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 418 71 3144959
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 419 659 3159437
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 420 101 3175097
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 421 1277 3189059
      prime_1277 prime_1279 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 422 599 3204911
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 423 59 3220661
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 424 5 3235961
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 425 617 3250631
      prime_617 prime_619 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_18 (n : ℕ) (hlo : 426 ≤ n)
    (hhi : n ≤ 450) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 426 197 3266369
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 427 11 3281909
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 428 521 3296789
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 429 5 3312731
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 430 1031 3327167
      prime_1031 prime_1033 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 431 569 3343127
      prime_569 prime_571 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 432 3359 3355871
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 433 71 3374729
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 434 17 3390389
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 435 521 3405527
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 436 59 3421667
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 437 11 3437429
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 438 11 3453179
      prime_11 prime_13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 439 197 3468779
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 440 227 3484571
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 441 827 3499829
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 442 881 3515669
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 443 461 3532019
      prime_461 prime_463 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 444 227 3548219
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 445 191 3564257
      prime_191 prime_193 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 446 227 3580259
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 447 2129 3594431
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 448 179 3612491
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 449 419 3628397
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 450 41 3644957
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_19 (n : ℕ) (hlo : 451 ≤ n)
    (hhi : n ≤ 475) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 451 599 3660617
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 452 2111 3675359
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 453 41 3693719
      prime_41 prime_43 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 454 269 3709817
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 455 29 3726419
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 456 269 3742577
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 457 29 3759251
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 458 179 3775571
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 459 5 3792251
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 460 641 3808157
      prime_641 prime_643 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 461 197 3825179
      prime_197 prime_199 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 462 239 3841751
      prime_239 prime_241 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 463 59 3858581
      prime_59 prime_61 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 464 5 3875321
      prime_5 prime_7 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 465 179 3891869
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 466 269 3908537
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 467 881 3924719
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 468 29 3942401
      prime_29 prime_31 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 469 269 3959027
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 470 101 3976097
      prime_101 prime_103 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 471 659 3992477
      prime_659 prime_661 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 472 191 4009919
      prime_191 prime_193 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 473 599 4026521
      prime_599 prime_601 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 474 419 4043747
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 475 227 4061021
      prime_227 prime_229 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block_20 (n : ℕ) (hlo : 476 ≤ n)
    (hhi : n ≤ 500) : 1 ≤ a (3 * n ^ 2) := by
  interval_cases n
  · exact ofWitness 476 419 4077947
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 477 521 4094999
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 478 3389 4109321
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 479 4517 4125419
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 480 179 4147019
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 481 179 4164317
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 482 71 4181759
      prime_71 prime_73 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 483 179 4199021
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 484 857 4215749
      prime_857 prime_859 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 485 179 4233869
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 486 179 4251347
      prime_179 prime_181 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 487 431 4268609
      prime_431 prime_433 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 488 281 4286309
      prime_281 prime_283 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 489 17 4304159
      prime_17 prime_19 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 490 881 4320917
      prime_881 prime_883 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 491 269 4339187
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 492 269 4356881
      prime_269 prime_271 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 493 1229 4373651
      prime_1229 prime_1231 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 494 149 4392497
      prime_149 prime_151 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 495 311 4410137
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 496 1427 4426859
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 497 311 4445849
      prime_311 prime_313 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 498 521 4463549
      prime_521 prime_523 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 499 419 4481597
      prime_419 prime_421 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact ofWitness 500 3119 4496879
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

private theorem finitePairs : OMA.R_oeis_a235644_R1.H1 := by
  intro n hn hupper
  by_cases h01 : n ≤ 25
  · exact block_01 n hn h01
  by_cases h02 : n ≤ 50
  · exact block_02 n (by omega) h02
  by_cases h03 : n ≤ 75
  · exact block_03 n (by omega) h03
  by_cases h04 : n ≤ 100
  · exact block_04 n (by omega) h04
  by_cases h05 : n ≤ 125
  · exact block_05 n (by omega) h05
  by_cases h06 : n ≤ 150
  · exact block_06 n (by omega) h06
  by_cases h07 : n ≤ 175
  · exact block_07 n (by omega) h07
  by_cases h08 : n ≤ 200
  · exact block_08 n (by omega) h08
  by_cases h09 : n ≤ 225
  · exact block_09 n (by omega) h09
  by_cases h10 : n ≤ 250
  · exact block_10 n (by omega) h10
  by_cases h11 : n ≤ 275
  · exact block_11 n (by omega) h11
  by_cases h12 : n ≤ 300
  · exact block_12 n (by omega) h12
  by_cases h13 : n ≤ 325
  · exact block_13 n (by omega) h13
  by_cases h14 : n ≤ 350
  · exact block_14 n (by omega) h14
  by_cases h15 : n ≤ 375
  · exact block_15 n (by omega) h15
  by_cases h16 : n ≤ 400
  · exact block_16 n (by omega) h16
  by_cases h17 : n ≤ 425
  · exact block_17 n (by omega) h17
  by_cases h18 : n ≤ 450
  · exact block_18 n (by omega) h18
  by_cases h19 : n ≤ 475
  · exact block_19 n (by omega) h19
  exact block_20 n (by omega) hupper

end OMA.OeisA235644Finite

theorem OMA.solution : OMA.R_oeis_a235644_R1.H1 :=
  OMA.OeisA235644Finite.finitePairs
