import OMAReductions.R_oeis_a343564_R1

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  unfold OMA.R_oeis_a343564_R1.H1
  intro n hn h1
  interval_cases n
  · -- n = 1: no such pair; evaluate a 1 directly
    decide +kernel
  · -- n = 2: no such pair; evaluate a 2 directly
    decide +kernel
  · -- n = 3: no such pair; evaluate a 3 directly
    decide +kernel
  · -- n = 4: Goldbach pair (3, 5) with 3 < 4 and 8 < 9, so 4 < a 4
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 4) (p := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 5: no such pair; evaluate a 5 directly
    decide +kernel
  · -- n = 6: Goldbach pair (5, 7) with 5 < 6 and 12 < 15, so 6 < a 6
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 6) (p := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 7: no such pair; evaluate a 7 directly
    decide +kernel
  · -- n = 8: no such pair; evaluate a 8 directly
    decide +kernel
  · -- n = 9: Goldbach pair (7, 11) with 7 < 9 and 18 < 21, so 9 < a 9
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 9) (p := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 10: Goldbach pair (7, 13) with 7 < 10 and 20 < 21, so 10 < a 10
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 10) (p := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 11: no such pair; evaluate a 11 directly
    decide +kernel
  · -- n = 12: Goldbach pair (11, 13) with 11 < 12 and 24 < 33, so 12 < a 12
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 12) (p := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 13: no such pair; evaluate a 13 directly
    decide +kernel
  · -- n = 14: Goldbach pair (11, 17) with 11 < 14 and 28 < 33, so 14 < a 14
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 14) (p := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 15: Goldbach pair (13, 17) with 13 < 15 and 30 < 39, so 15 < a 15
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 15) (p := 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 16: Goldbach pair (13, 19) with 13 < 16 and 32 < 39, so 16 < a 16
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 16) (p := 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 17: no such pair; evaluate a 17 directly
    decide +kernel
  · -- n = 18: Goldbach pair (17, 19) with 17 < 18 and 36 < 51, so 18 < a 18
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 18) (p := 17)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 19: no such pair; evaluate a 19 directly
    decide +kernel
  · -- n = 20: Goldbach pair (17, 23) with 17 < 20 and 40 < 51, so 20 < a 20
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 20) (p := 17)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 21: Goldbach pair (19, 23) with 19 < 21 and 42 < 57, so 21 < a 21
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 21) (p := 19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 22: no such pair; evaluate a 22 directly
    decide +kernel
  · -- n = 23: Goldbach pair (17, 29) with 17 < 23 and 46 < 51, so 23 < a 23
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 23) (p := 17)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 24: Goldbach pair (19, 29) with 19 < 24 and 48 < 57, so 24 < a 24
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 24) (p := 19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 25: Goldbach pair (19, 31) with 19 < 25 and 50 < 57, so 25 < a 25
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 25) (p := 19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 26: Goldbach pair (23, 29) with 23 < 26 and 52 < 69, so 26 < a 26
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 26) (p := 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 27: Goldbach pair (23, 31) with 23 < 27 and 54 < 69, so 27 < a 27
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 27) (p := 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 28: Goldbach pair (19, 37) with 19 < 28 and 56 < 57, so 28 < a 28
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 28) (p := 19)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 29: no such pair; evaluate a 29 directly
    decide +kernel
  · -- n = 30: Goldbach pair (29, 31) with 29 < 30 and 60 < 87, so 30 < a 30
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 30) (p := 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 31: no such pair; evaluate a 31 directly
    decide +kernel
  · -- n = 32: Goldbach pair (23, 41) with 23 < 32 and 64 < 69, so 32 < a 32
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 32) (p := 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 33: Goldbach pair (29, 37) with 29 < 33 and 66 < 87, so 33 < a 33
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 33) (p := 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 34: Goldbach pair (31, 37) with 31 < 34 and 68 < 93, so 34 < a 34
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 34) (p := 31)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 35: Goldbach pair (29, 41) with 29 < 35 and 70 < 87, so 35 < a 35
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 35) (p := 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 36: Goldbach pair (31, 41) with 31 < 36 and 72 < 93, so 36 < a 36
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 36) (p := 31)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 37: Goldbach pair (31, 43) with 31 < 37 and 74 < 93, so 37 < a 37
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 37) (p := 31)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 38: Goldbach pair (29, 47) with 29 < 38 and 76 < 87, so 38 < a 38
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 38) (p := 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 39: Goldbach pair (37, 41) with 37 < 39 and 78 < 111, so 39 < a 39
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 39) (p := 37)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 40: Goldbach pair (37, 43) with 37 < 40 and 80 < 111, so 40 < a 40
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 40) (p := 37)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 41: Goldbach pair (29, 53) with 29 < 41 and 82 < 87, so 41 < a 41
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 41) (p := 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 42: Goldbach pair (41, 43) with 41 < 42 and 84 < 123, so 42 < a 42
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 42) (p := 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 43: no such pair; evaluate a 43 directly
    decide +kernel
  · -- n = 44: Goldbach pair (41, 47) with 41 < 44 and 88 < 123, so 44 < a 44
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 44) (p := 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 45: Goldbach pair (43, 47) with 43 < 45 and 90 < 129, so 45 < a 45
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 45) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 46: Goldbach pair (31, 61) with 31 < 46 and 92 < 93, so 46 < a 46
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 46) (p := 31)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 47: Goldbach pair (41, 53) with 41 < 47 and 94 < 123, so 47 < a 47
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 47) (p := 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 48: Goldbach pair (43, 53) with 43 < 48 and 96 < 129, so 48 < a 48
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 48) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 49: Goldbach pair (37, 61) with 37 < 49 and 98 < 111, so 49 < a 49
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 49) (p := 37)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 50: Goldbach pair (47, 53) with 47 < 50 and 100 < 141, so 50 < a 50
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 50) (p := 47)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 51: Goldbach pair (43, 59) with 43 < 51 and 102 < 129, so 51 < a 51
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 51) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 52: Goldbach pair (43, 61) with 43 < 52 and 104 < 129, so 52 < a 52
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 52) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 53: Goldbach pair (47, 59) with 47 < 53 and 106 < 141, so 53 < a 53
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 53) (p := 47)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 54: Goldbach pair (47, 61) with 47 < 54 and 108 < 141, so 54 < a 54
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 54) (p := 47)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 55: Goldbach pair (43, 67) with 43 < 55 and 110 < 129, so 55 < a 55
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 55) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 56: Goldbach pair (53, 59) with 53 < 56 and 112 < 159, so 56 < a 56
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 56) (p := 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 57: Goldbach pair (53, 61) with 53 < 57 and 114 < 159, so 57 < a 57
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 57) (p := 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 58: Goldbach pair (43, 73) with 43 < 58 and 116 < 129, so 58 < a 58
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 58) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 59: Goldbach pair (47, 71) with 47 < 59 and 118 < 141, so 59 < a 59
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 59) (p := 47)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 60: Goldbach pair (59, 61) with 59 < 60 and 120 < 177, so 60 < a 60
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 60) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 61: Goldbach pair (43, 79) with 43 < 61 and 122 < 129, so 61 < a 61
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 61) (p := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 62: Goldbach pair (53, 71) with 53 < 62 and 124 < 159, so 62 < a 62
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 62) (p := 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 63: Goldbach pair (59, 67) with 59 < 63 and 126 < 177, so 63 < a 63
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 63) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 64: Goldbach pair (61, 67) with 61 < 64 and 128 < 183, so 64 < a 64
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 64) (p := 61)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 65: Goldbach pair (59, 71) with 59 < 65 and 130 < 177, so 65 < a 65
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 65) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 66: Goldbach pair (61, 71) with 61 < 66 and 132 < 183, so 66 < a 66
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 66) (p := 61)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 67: Goldbach pair (61, 73) with 61 < 67 and 134 < 183, so 67 < a 67
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 67) (p := 61)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 68: Goldbach pair (53, 83) with 53 < 68 and 136 < 159, so 68 < a 68
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 68) (p := 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 69: Goldbach pair (67, 71) with 67 < 69 and 138 < 201, so 69 < a 69
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 69) (p := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 70: Goldbach pair (67, 73) with 67 < 70 and 140 < 201, so 70 < a 70
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 70) (p := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 71: Goldbach pair (59, 83) with 59 < 71 and 142 < 177, so 71 < a 71
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 71) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 72: Goldbach pair (71, 73) with 71 < 72 and 144 < 213, so 72 < a 72
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 72) (p := 71)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 73: Goldbach pair (67, 79) with 67 < 73 and 146 < 201, so 73 < a 73
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 73) (p := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 74: Goldbach pair (59, 89) with 59 < 74 and 148 < 177, so 74 < a 74
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 74) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 75: Goldbach pair (71, 79) with 71 < 75 and 150 < 213, so 75 < a 75
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 75) (p := 71)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 76: Goldbach pair (73, 79) with 73 < 76 and 152 < 219, so 76 < a 76
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 76) (p := 73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 77: Goldbach pair (71, 83) with 71 < 77 and 154 < 213, so 77 < a 77
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 77) (p := 71)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 78: Goldbach pair (73, 83) with 73 < 78 and 156 < 219, so 78 < a 78
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 78) (p := 73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 79: Goldbach pair (61, 97) with 61 < 79 and 158 < 183, so 79 < a 79
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 79) (p := 61)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 80: Goldbach pair (71, 89) with 71 < 80 and 160 < 213, so 80 < a 80
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 80) (p := 71)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 81: Goldbach pair (79, 83) with 79 < 81 and 162 < 237, so 81 < a 81
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 81) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 82: Goldbach pair (67, 97) with 67 < 82 and 164 < 201, so 82 < a 82
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 82) (p := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 83: Goldbach pair (59, 107) with 59 < 83 and 166 < 177, so 83 < a 83
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 83) (p := 59)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 84: Goldbach pair (79, 89) with 79 < 84 and 168 < 237, so 84 < a 84
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 84) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 85: Goldbach pair (73, 97) with 73 < 85 and 170 < 219, so 85 < a 85
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 85) (p := 73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 86: Goldbach pair (83, 89) with 83 < 86 and 172 < 249, so 86 < a 86
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 86) (p := 83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 87: Goldbach pair (73, 101) with 73 < 87 and 174 < 219, so 87 < a 87
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 87) (p := 73)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 88: Goldbach pair (79, 97) with 79 < 88 and 176 < 237, so 88 < a 88
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 88) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 89: Goldbach pair (71, 107) with 71 < 89 and 178 < 213, so 89 < a 89
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 89) (p := 71)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 90: Goldbach pair (83, 97) with 83 < 90 and 180 < 249, so 90 < a 90
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 90) (p := 83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 91: Goldbach pair (79, 103) with 79 < 91 and 182 < 237, so 91 < a 91
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 91) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 92: Goldbach pair (83, 101) with 83 < 92 and 184 < 249, so 92 < a 92
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 92) (p := 83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 93: Goldbach pair (89, 97) with 89 < 93 and 186 < 267, so 93 < a 93
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 93) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 94: Goldbach pair (79, 109) with 79 < 94 and 188 < 237, so 94 < a 94
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 94) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 95: Goldbach pair (89, 101) with 89 < 95 and 190 < 267, so 95 < a 95
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 95) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 96: Goldbach pair (89, 103) with 89 < 96 and 192 < 267, so 96 < a 96
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 96) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 97: Goldbach pair (67, 127) with 67 < 97 and 194 < 201, so 97 < a 97
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 97) (p := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 98: Goldbach pair (89, 107) with 89 < 98 and 196 < 267, so 98 < a 98
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 98) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 99: Goldbach pair (97, 101) with 97 < 99 and 198 < 291, so 99 < a 99
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 99) (p := 97)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 100: Goldbach pair (97, 103) with 97 < 100 and 200 < 291, so 100 < a 100
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 100) (p := 97)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 101: Goldbach pair (89, 113) with 89 < 101 and 202 < 267, so 101 < a 101
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 101) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 102: Goldbach pair (101, 103) with 101 < 102 and 204 < 303, so 102 < a 102
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 102) (p := 101)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 103: Goldbach pair (97, 109) with 97 < 103 and 206 < 291, so 103 < a 103
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 103) (p := 97)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 104: Goldbach pair (101, 107) with 101 < 104 and 208 < 303, so 104 < a 104
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 104) (p := 101)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 105: Goldbach pair (103, 107) with 103 < 105 and 210 < 309, so 105 < a 105
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 105) (p := 103)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 106: Goldbach pair (103, 109) with 103 < 106 and 212 < 309, so 106 < a 106
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 106) (p := 103)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 107: Goldbach pair (101, 113) with 101 < 107 and 214 < 303, so 107 < a 107
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 107) (p := 101)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 108: Goldbach pair (107, 109) with 107 < 108 and 216 < 321, so 108 < a 108
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 108) (p := 107)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 109: Goldbach pair (79, 139) with 79 < 109 and 218 < 237, so 109 < a 109
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 109) (p := 79)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 110: Goldbach pair (107, 113) with 107 < 110 and 220 < 321, so 110 < a 110
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 110) (p := 107)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 111: Goldbach pair (109, 113) with 109 < 111 and 222 < 327, so 111 < a 111
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 111) (p := 109)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 112: Goldbach pair (97, 127) with 97 < 112 and 224 < 291, so 112 < a 112
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 112) (p := 97)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 113: Goldbach pair (89, 137) with 89 < 113 and 226 < 267, so 113 < a 113
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 113) (p := 89)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 114: Goldbach pair (101, 127) with 101 < 114 and 228 < 303, so 114 < a 114
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 114) (p := 101)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 115: Goldbach pair (103, 127) with 103 < 115 and 230 < 309, so 115 < a 115
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 115) (p := 103)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 116: Goldbach pair (101, 131) with 101 < 116 and 232 < 303, so 116 < a 116
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 116) (p := 101)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 117: Goldbach pair (107, 127) with 107 < 117 and 234 < 321, so 117 < a 117
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 117) (p := 107)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 118: Goldbach pair (109, 127) with 109 < 118 and 236 < 327, so 118 < a 118
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 118) (p := 109)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 119: Goldbach pair (107, 131) with 107 < 119 and 238 < 321, so 119 < a 119
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 119) (p := 107)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)
  · -- n = 120: Goldbach pair (113, 127) with 113 < 120 and 240 < 339, so 120 < a 120
    exact iff_of_false (Nat.not_le.mpr (OMA.R_oeis_a343564_R1.lt_a_of_prime_pair (n := 120) (p := 113)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by decide)

