import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/243362
-- The defining octic and coefficient tables are due to @MK-Henry.

open Polynomial

private theorem unitScale {O : Type*} [CommRing O] (h2 : IsUnit (2 : O))
    (h5 : IsUnit (5 : O)) {d : O} {i j : ℕ} (hd : (2 : O) ^ i * 5 ^ j = d) :
    IsUnit d := hd ▸ (h2.pow i).mul (h5.pow j)

private theorem existsScaled {O : Type*} [CommRing O] {d : O} (hd : IsUnit d)
    (rhs : O) : ∃ x : O, d * x = rhs := by
  obtain ⟨inv, hinv⟩ := hd.exists_right_inv
  exact ⟨inv * rhs, by rw [← mul_assoc, hinv, one_mul]⟩

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro O _ k gt a b c t N Den Wp hk h30 hGt hA hB hc hT hN hD hwp r s f hr hs hf
  have h2 : IsUnit (2 : O) := isUnit_of_mul_isUnit_left (y := 15) (by norm_num; exact h30)
  have h5 : IsUnit (5 : O) := isUnit_of_mul_isUnit_left (y := 6) (by norm_num; exact h30)
  have h8 : IsUnit (8 : O) := unitScale h2 h5 (i := 3) (j := 0) (by norm_num)
  have hR : 4 * r = k ^ 2 - 2 * k + 1 := by linear_combination 4 * hr - hc
  have hS : 8 * s = -5 * k ^ 7 - 2 * k ^ 6 - 33 * k ^ 5 + 54 * k ^ 4 - 26 * k ^ 3 - 35 * k ^ 2 + 4 * k - 5 := by
    linear_combination 8 * hs - 8 * hr + hT + 2 * hR
  obtain ⟨l2, hL2⟩ := existsScaled h8 (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2
    + 6 * k + 39)
  obtain ⟨l3, hL3⟩ := existsScaled h8 (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2
    + 6 * k + 23)
  obtain ⟨g, hG⟩ := existsScaled h8 (5 * k ^ 7 + 2 * k ^ 6 + 33 * k ^ 5 - 54 * k ^ 4 + 26 * k ^ 3 + 37 * k ^ 2
    - 8 * k + 7)
  let dv := Den.eval r
  let nv := N.eval r
  let dd := (derivative Den).eval r
  let nd := (derivative N).eval r
  have hnEval := congrArg (fun P : O[X] => P.eval r) hN
  have hdEval := congrArg (fun P : O[X] => P.eval r) hD
  have hnDiff := congrArg (fun P : O[X] => (derivative P).eval r) hN
  have hdDiff := congrArg (fun P : O[X] => (derivative P).eval r) hD
  norm_num [Fin.sum_univ_succ, eval_finsetSum] at hnEval hdEval
  norm_num [Fin.sum_univ_succ, derivative_sum, derivative_C_mul_X_pow,
    derivative_natCast_mul, eval_finsetSum] at hnDiff hdDiff
  simp only [← C_pow, derivative_C, eval_zero] at hnDiff hdDiff
  have hdVal : 80 * dv =
      80 * r ^ 3 - 36 * r ^ 2 * k ^ 7 + 16 * r ^ 2 * k ^ 6 - 236 * r ^ 2 * k ^ 5 + 600 * r ^ 2 * k ^ 4
        - 600 * r ^ 2 * k ^ 3 + 68 * r ^ 2 * k ^ 2 + 72 * r ^ 2 * k - 12 * r ^ 2 + 10 * r * k ^ 7
        - 60 * r * k ^ 6 + 90 * r * k ^ 5 - 535 * r * k ^ 4 + 1040 * r * k ^ 3 - 960 * r * k ^ 2 + 260 * r * k
        - 85 * r := by
    dsimp only [dv]
    linear_combination hdEval
  have hnVal : 20480 * nv =
      -768 * r ^ 4 * k ^ 7 - 1024 * r ^ 4 * k ^ 6 - 5376 * r ^ 4 * k ^ 5 + 3840 * r ^ 4 * k ^ 4
        + 3840 * r ^ 4 * k ^ 3 - 6656 * r ^ 4 * k ^ 2 - 5888 * r ^ 4 * k - 4352 * r ^ 4
        - 14336 * r ^ 3 * k ^ 7 - 7424 * r ^ 3 * k ^ 6 - 93952 * r ^ 3 * k ^ 5 + 143360 * r ^ 3 * k ^ 4
        - 48640 * r ^ 3 * k ^ 3 - 122112 * r ^ 3 * k ^ 2 + 9472 * r ^ 3 * k - 13824 * r ^ 3
        - 100608 * r ^ 2 * k ^ 7 - 20224 * r ^ 2 * k ^ 6 - 664576 * r ^ 2 * k ^ 5 + 1222880 * r ^ 2 * k ^ 4
        - 795520 * r ^ 2 * k ^ 3 - 474816 * r ^ 2 * k ^ 2 + 88192 * r ^ 2 * k - 78112 * r ^ 2
        - 49344 * r * k ^ 7 + 93424 * r * k ^ 6 - 364896 * r * k ^ 5 + 1318480 * r * k ^ 4
        - 2056320 * r * k ^ 3 + 1499152 * r * k ^ 2 - 407392 * r * k + 113328 * r + 125195 * k ^ 7
        + 78145 * k ^ 6 + 809715 * k ^ 5 - 1157970 * k ^ 4 + 139565 * k ^ 3 + 1480385 * k ^ 2 - 344875 * k
        + 178560 := by
    dsimp only [nv]
    linear_combination hnEval
  have hdDer : 80 * dd =
      240 * r ^ 2 - 72 * r * k ^ 7 + 32 * r * k ^ 6 - 472 * r * k ^ 5 + 1200 * r * k ^ 4 - 1200 * r * k ^ 3
        + 136 * r * k ^ 2 + 144 * r * k - 24 * r + 10 * k ^ 7 - 60 * k ^ 6 + 90 * k ^ 5 - 535 * k ^ 4
        + 1040 * k ^ 3 - 960 * k ^ 2 + 260 * k - 85 := by
    dsimp only [dd]
    linear_combination hdDiff
  have hnDer : 20480 * nd =
      -3072 * r ^ 3 * k ^ 7 - 4096 * r ^ 3 * k ^ 6 - 21504 * r ^ 3 * k ^ 5 + 15360 * r ^ 3 * k ^ 4
        + 15360 * r ^ 3 * k ^ 3 - 26624 * r ^ 3 * k ^ 2 - 23552 * r ^ 3 * k - 17408 * r ^ 3
        - 43008 * r ^ 2 * k ^ 7 - 22272 * r ^ 2 * k ^ 6 - 281856 * r ^ 2 * k ^ 5 + 430080 * r ^ 2 * k ^ 4
        - 145920 * r ^ 2 * k ^ 3 - 366336 * r ^ 2 * k ^ 2 + 28416 * r ^ 2 * k - 41472 * r ^ 2
        - 201216 * r * k ^ 7 - 40448 * r * k ^ 6 - 1329152 * r * k ^ 5 + 2445760 * r * k ^ 4
        - 1591040 * r * k ^ 3 - 949632 * r * k ^ 2 + 176384 * r * k - 156224 * r - 49344 * k ^ 7
        + 93424 * k ^ 6 - 364896 * k ^ 5 + 1318480 * k ^ 4 - 2056320 * k ^ 3 + 1499152 * k ^ 2 - 407392 * k
        + 113328 := by
    dsimp only [nd]
    linear_combination hnDiff
  -- Reduce the evaluations and their derivatives modulo the seed octic.
  have hDv : 80 * dv = 26 * k ^ 7 - 35 * k ^ 6 + 184 * k ^ 5 - 585 * k ^ 4 + 840 * k ^ 3 - 543 * k ^ 2
    + 150 * k - 37 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 4) (i := 2) (j := 0) (by norm_num))).mp
    linear_combination 4 * hdVal +
      (80 * r ^ 2 - 36 * r * k ^ 7 + 16 * r * k ^ 6 - 236 * r * k ^ 5 + 600 * r * k ^ 4 - 600 * r * k ^ 3
        + 88 * r * k ^ 2 + 32 * r * k + 8 * r - 9 * k ^ 9 + 22 * k ^ 8 - 66 * k ^ 7 + 212 * k ^ 6
        - 419 * k ^ 5 - 63 * k ^ 4 + 854 * k ^ 3 - 952 * k ^ 2 + 264 * k - 83) * hR +
      (-9 * k ^ 3 + 49 * k ^ 2 - 105 * k + 65) * hk
  have hNv : 20480 * nv = -34368 * k ^ 7 + 63040 * k ^ 6 - 251456 * k ^ 5 + 894080 * k ^ 4 - 1383360 * k ^ 3
    + 998464 * k ^ 2 - 272320 * k + 75008 := by
    linear_combination 1 * hnVal +
      (-192 * r ^ 3 * k ^ 7 - 256 * r ^ 3 * k ^ 6 - 1344 * r ^ 3 * k ^ 5 + 960 * r ^ 3 * k ^ 4
        + 960 * r ^ 3 * k ^ 3 - 1664 * r ^ 3 * k ^ 2 - 1472 * r ^ 3 * k - 1088 * r ^ 3 - 48 * r ^ 2 * k ^ 9
        + 32 * r ^ 2 * k ^ 8 - 3840 * r ^ 2 * k ^ 7 - 1008 * r ^ 2 * k ^ 6 - 24064 * r ^ 2 * k ^ 5
        + 35184 * r ^ 2 * k ^ 4 - 11456 * r ^ 2 * k ^ 3 - 30480 * r ^ 2 * k ^ 2 + 2544 * r ^ 2 * k
        - 3728 * r ^ 2 - 12 * r * k ^ 11 + 32 * r * k ^ 10 - 988 * r * k ^ 9 + 1676 * r * k ^ 8
        - 31624 * r * k ^ 7 + 15520 * r * k ^ 6 - 192616 * r * k ^ 5 + 312624 * r * k ^ 4 - 185868 * r * k ^ 3
        - 128528 * r * k ^ 2 + 24548 * r * k - 20460 * r - 3 * k ^ 13 + 14 * k ^ 12 - 266 * k ^ 11
        + 921 * k ^ 10 - 8991 * k ^ 9 + 20111 * k ^ 8 - 76156 * k ^ 7 + 201700 * k ^ 6 - 342157 * k ^ 5
        + 468578 * k ^ 4 - 490146 * k ^ 3 + 325267 * k ^ 2 - 85481 * k + 23217) * hR +
      (-3 * k ^ 7 + 23 * k ^ 6 - 299 * k ^ 5 + 1584 * k ^ 4 - 10429 * k ^ 3 + 36283 * k ^ 2 - 77701 * k
        + 126769) * hk
  have hDd : 80 * dd = -78 * k ^ 7 - 76 * k ^ 6 - 494 * k ^ 5 + 540 * k ^ 4 + 340 * k ^ 3 - 1366 * k ^ 2
    + 328 * k - 138 := by
    linear_combination 1 * hdDer +
      (60 * r - 18 * k ^ 7 + 8 * k ^ 6 - 118 * k ^ 5 + 300 * k ^ 4 - 300 * k ^ 3 + 49 * k ^ 2 + 6 * k + 9) * hR +
      (-18 * k + 62) * hk
  have hNd : 20480 * nd = -203264 * k ^ 7 + 8704 * k ^ 6 - 1354240 * k ^ 5 + 2810880 * k ^ 4 - 2419200 * k ^ 3
    - 107008 * k ^ 2 - 41472 * k - 87040 := by
    linear_combination 1 * hnDer +
      (-768 * r ^ 2 * k ^ 7 - 1024 * r ^ 2 * k ^ 6 - 5376 * r ^ 2 * k ^ 5 + 3840 * r ^ 2 * k ^ 4
        + 3840 * r ^ 2 * k ^ 3 - 6656 * r ^ 2 * k ^ 2 - 5888 * r ^ 2 * k - 4352 * r ^ 2 - 192 * r * k ^ 9
        + 128 * r * k ^ 8 - 11776 * r * k ^ 7 - 2176 * r * k ^ 6 - 72768 * r * k ^ 5 + 104896 * r * k ^ 4
        - 33664 * r * k ^ 3 - 91392 * r * k ^ 2 + 7808 * r * k - 11456 * r - 48 * k ^ 11 + 128 * k ^ 10
        - 3056 * k ^ 9 + 5376 * k ^ 8 - 70352 * k ^ 7 + 51952 * k ^ 6 - 411344 * k ^ 5 + 631648 * k ^ 4
        - 358528 * k ^ 3 - 267024 * k ^ 2 + 51776 * k - 41920) * hR +
      (-48 * k ^ 5 + 272 * k ^ 4 - 3296 * k ^ 3 + 12672 * k ^ 2 - 71856 * k + 158448) * hk
  have hF : 32 * f = 37 * k ^ 7 + 14 * k ^ 6 + 241 * k ^ 5 - 406 * k ^ 4 + 194 * k ^ 3 + 277 * k ^ 2 - 60 * k
    + 39 := by
    rw [hf]
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 16) (i := 4) (j := 0) (by norm_num))).mp
    linear_combination (128 * r ^ 2 + 128 * r * a + 32 * r * k ^ 2 - 64 * r * k + 32 * r + 32 * a * k ^ 2
      - 64 * a * k + 32 * a + 128 * b + 8 * k ^ 4 - 32 * k ^ 3 + 48 * k ^ 2 - 32 * k + 8) * hR +
      (k ^ 4 - 4 * k ^ 3 + 6 * k ^ 2 - 4 * k + 1) * hA +
      (8 * k ^ 2 - 16 * k + 8) * hB +
      (67 * k ^ 3 - 309 * k ^ 2 + 593 * k - 687) * hk
  -- Scaled inverse identities certify the three units over any ring in the target.
  have hFInv : f * (-19 * k ^ 7 - 20 * k ^ 6 - 145 * k ^ 5 + 106 * k ^ 4 - 74 * k ^ 3
      - 91 * k ^ 2 + 18 * k + 137) = 2 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 32) (i := 5) (j := 0) (by norm_num))).mp
    linear_combination (-19 * k ^ 7 - 20 * k ^ 6 - 145 * k ^ 5 + 106 * k ^ 4 - 74 * k ^ 3 - 91 * k ^ 2
      + 18 * k + 137) * hF +
      (-703 * k ^ 6 - 303 * k ^ 5 - 5000 * k ^ 4 + 6986 * k ^ 3 - 5872 * k ^ 2 - 2239 * k + 5279) * hk
  have hDInv : dv * (-67 * k ^ 7 + 408 * k ^ 6 + 415 * k ^ 5 + 4570 * k ^ 4 + 150 * k ^ 3
      - 579 * k ^ 2 + 1446 * k + 2745) = 40 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 80) (i := 4) (j := 1) (by norm_num))).mp
    linear_combination (-67 * k ^ 7 + 408 * k ^ 6 + 415 * k ^ 5 + 4570 * k ^ 4 + 150 * k ^ 3 - 579 * k ^ 2
      + 1446 * k + 2745) * hDv +
      (-1742 * k ^ 6 + 14695 * k ^ 5 - 18319 * k ^ 4 + 121822 * k ^ 3 - 265374 * k ^ 2 + 253483 * k - 104765) * hk
  have hTInv : t * (k ^ 7 - 4 * k ^ 6 - k ^ 5 - 46 * k ^ 4 + 14 * k ^ 3 + 25 * k ^ 2
      - 6 * k - 31) = 8 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 8) (i := 3) (j := 0) (by norm_num))).mp
    linear_combination (k ^ 7 - 4 * k ^ 6 - k ^ 5 - 46 * k ^ 4 + 14 * k ^ 3 + 25 * k ^ 2 - 6 * k - 31) * hT +
      (-5 * k ^ 6 + 23 * k ^ 5 - 8 * k ^ 4 + 230 * k ^ 3 - 200 * k ^ 2 - 53 * k + 153) * hk
  have hSlope2 : 2 * f * l2 = 3 * r ^ 2 + 2 * a * r + b := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 128) (i := 7) (j := 0) (by norm_num))).mp
    linear_combination (8 * l2) * hF +
      (37 * k ^ 7 + 14 * k ^ 6 + 241 * k ^ 5 - 406 * k ^ 4 + 194 * k ^ 3 + 277 * k ^ 2 - 60 * k + 39) * hL2 +
      (-96 * r - 64 * a - 24 * k ^ 2 + 48 * k - 24) * hR +
      (-2 * k ^ 2 + 4 * k - 2) * hA +
      (-8) * hB +
      (-37 * k ^ 6 + 171 * k ^ 5 - 60 * k ^ 4 + 1690 * k ^ 3 - 1524 * k ^ 2 - 543 * k + 1503) * hk
  have hDouble : s = f * l2 ^ 2 - a - 2 * r := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 2048) (i := 11) (j := 0) (by norm_num))).mp
    linear_combination (256) * hS +
      (-64 * l2 ^ 2) * hF +
      (-296 * l2 * k ^ 7 - 112 * l2 * k ^ 6 - 1928 * l2 * k ^ 5 + 3248 * l2 * k ^ 4 - 1552 * l2 * k ^ 3
        - 2216 * l2 * k ^ 2 + 480 * l2 * k - 312 * l2 + 37 * k ^ 14 - 134 * k ^ 13 + 148 * k ^ 12
        - 3086 * k ^ 11 + 1451 * k ^ 10 - 10058 * k ^ 9 + 20816 * k ^ 8 - 10108 * k ^ 7 - 22264 * k ^ 6
        + 4486 * k ^ 5 + 18961 * k ^ 4 - 10182 * k ^ 3 - 9468 * k ^ 2 + 2106 * k - 1521) * hL2 +
      (64) * hA +
      (1024) * hR +
      (-37 * k ^ 13 + 319 * k ^ 12 - 707 * k ^ 11 + 3461 * k ^ 10 - 16608 * k ^ 9 + 8226 * k ^ 8
        - 69770 * k ^ 7 + 88814 * k ^ 6 + 30714 * k ^ 5 - 104120 * k ^ 4 - 66209 * k ^ 3 + 104507 * k ^ 2
        + 12729 * k - 55415) * hk
  have hGDef : g = -(l2 * t + 1) := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 64) (i := 6) (j := 0) (by norm_num))).mp
    linear_combination (8) * hG +
      (8 * t) * hL2 +
      (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 39) * hT +
      (5 * k ^ 6 - 23 * k ^ 5 + 8 * k ^ 4 - 230 * k ^ 3 + 200 * k ^ 2 + 53 * k - 153) * hk
  have hSlope3 : l3 * t = g - 1 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 64) (i := 6) (j := 0) (by norm_num))).mp
    linear_combination (8 * t) * hL3 +
      (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 23) * hT +
      (-8) * hG +
      (5 * k ^ 6 - 23 * k ^ 5 + 8 * k ^ 4 - 230 * k ^ 3 + 200 * k ^ 2 + 53 * k - 153) * hk
  have hTriple : s = f * l3 ^ 2 - a - r - s := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 2048) (i := 11) (j := 0) (by norm_num))).mp
    linear_combination (512) * hS +
      (-64 * l3 ^ 2) * hF +
      (-296 * l3 * k ^ 7 - 112 * l3 * k ^ 6 - 1928 * l3 * k ^ 5 + 3248 * l3 * k ^ 4 - 1552 * l3 * k ^ 3
        - 2216 * l3 * k ^ 2 + 480 * l3 * k - 312 * l3 + 37 * k ^ 14 - 134 * k ^ 13 + 148 * k ^ 12
        - 3086 * k ^ 11 + 1451 * k ^ 10 - 10058 * k ^ 9 + 20816 * k ^ 8 - 9516 * k ^ 7 - 22040 * k ^ 6
        + 8342 * k ^ 5 + 12465 * k ^ 4 - 7078 * k ^ 3 - 5036 * k ^ 2 + 1146 * k - 897) * hL3 +
      (64) * hA +
      (512) * hR +
      (-37 * k ^ 13 + 319 * k ^ 12 - 707 * k ^ 11 + 3461 * k ^ 10 - 16608 * k ^ 9 + 8226 * k ^ 8
        - 69770 * k ^ 7 + 87630 * k ^ 6 + 36186 * k ^ 5 - 106040 * k ^ 4 - 12129 * k ^ 3 + 55739 * k ^ 2
        - 359 * k - 18519) * hk
  have hNVal : nv = s * dv := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 20480) (i := 12) (j := 1) (by norm_num))).mp
    linear_combination (1) * hNv +
      (-2560 * dv) * hS +
      (160 * k ^ 7 + 64 * k ^ 6 + 1056 * k ^ 5 - 1728 * k ^ 4 + 832 * k ^ 3 + 1120 * k ^ 2 - 128 * k + 160) * hDv +
      (4160 * k ^ 6 - 8096 * k ^ 5 + 33632 * k ^ 4 - 111552 * k ^ 3 + 192832 * k ^ 2 - 174496 * k + 69088) * hk
  have hWVal : nd * dv - nv * dd = -g * gt * dv ^ 2 := by
    apply (IsUnit.mul_right_inj (unitScale h2 h5 (d := 512000) (i := 12) (j := 3) (by norm_num))).mp
    linear_combination (25 * dv) * hNd +
      (-25 * dd) * hNv +
      (10740 * k ^ 7 - 19700 * k ^ 6 + 78580 * k ^ 5 - 279400 * k ^ 4 + 432300 * k ^ 3 - 312020 * k ^ 2
        + 85100 * k - 23440) * hDd +
      (64000 * gt * dv ^ 2) * hG +
      (64000 * dv ^ 2 * k ^ 7 + 25600 * dv ^ 2 * k ^ 6 + 422400 * dv ^ 2 * k ^ 5 - 691200 * dv ^ 2 * k ^ 4
        + 332800 * dv ^ 2 * k ^ 3 + 473600 * dv ^ 2 * k ^ 2 - 102400 * dv ^ 2 * k + 89600 * dv ^ 2) * hGt +
      (2400 * dv * k ^ 14 + 4160 * dv * k ^ 13 + 33920 * dv * k ^ 12 - 10080 * dv * k ^ 11
        + 72000 * dv * k ^ 10 - 210240 * dv * k ^ 9 + 184320 * dv * k ^ 8 + 336000 * dv * k ^ 7
        - 276160 * dv * k ^ 6 - 126080 * dv * k ^ 5 + 234720 * dv * k ^ 4 + 94400 * dv * k ^ 3
        + 11520 * dv * k ^ 2 + 23200 * dv * k + 2240 * dv + 780 * k ^ 21 + 302 * k ^ 20 + 14724 * k ^ 19
        - 26098 * k ^ 18 + 100606 * k ^ 17 - 343662 * k ^ 16 + 723618 * k ^ 15 - 1310874 * k ^ 14
        + 2610658 * k ^ 13 - 3226004 * k ^ 12 + 541302 * k ^ 11 + 3506854 * k ^ 10 - 3313184 * k ^ 9
        - 401422 * k ^ 8 + 1910382 * k ^ 7 - 739778 * k ^ 6 - 609066 * k ^ 5 + 1095870 * k ^ 4
        - 912010 * k ^ 3 - 10472 * k ^ 2 - 19490 * k - 28236) * hDv +
      (20280 * k ^ 20 - 39728 * k ^ 19 + 413542 * k ^ 18 - 1588106 * k ^ 17 + 5132148 * k ^ 16
        - 17304426 * k ^ 15 + 47341030 * k ^ 14 - 104280114 * k ^ 13 + 208747222 * k ^ 12 - 359285344 * k ^ 11
        + 436008756 * k ^ 10 - 261234256 * k ^ 9 - 125742700 * k ^ 8 + 423107798 * k ^ 7 - 421141554 * k ^ 6
        + 205460702 * k ^ 5 + 12552934 * k ^ 4 - 99301748 * k ^ 3 + 67163610 * k ^ 2 - 18666938 * k
        + 4279452) * hk
  have hfUnit : IsUnit f := isUnit_of_mul_isUnit_left (hFInv.symm ▸ h2)
  have hdUnit : IsUnit dv := isUnit_of_mul_isUnit_left
    (hDInv.symm ▸ unitScale h2 h5 (d := 40) (i := 3) (j := 1) (by norm_num))
  have htUnit : IsUnit t := isUnit_of_mul_isUnit_left (hTInv.symm ▸ h8)
  have hst : s - r = t := by rw [hs, hr]; ring
  refine ⟨l2, l3, g, hfUnit, hdUnit, ?_, hSlope2, hDouble, ?_, ?_, hTriple, hNVal, ?_⟩
  · rwa [hst]
  · rw [hst]
    exact hGDef
  · rw [hst]
    exact hSlope3
  · rw [hwp, eval_sub, eval_mul, eval_mul]
    exact hWVal
