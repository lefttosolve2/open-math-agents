import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

/-! Step H1: explicit near-perfect permutations for every n = 1 mod 3 with n <= 58, found by
local search; the Latin squares come from the reduction lemma `cyclic_half`. -/

namespace OMA.LatinH1
open OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

def s1 : Fin 1 → Fin 1 := ![0]
theorem w1 : ∃ L : Fin 1 → Fin 1 → Fin 1, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (1 : ℕ) * ((1 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 1) (by norm_num) s1 (by decide +kernel) (by decide +kernel)

def s4 : Fin 4 → Fin 4 := ![0, 2, 3, 1]
theorem w4 : ∃ L : Fin 4 → Fin 4 → Fin 4, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (4 : ℕ) * ((4 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 4) (by norm_num) s4 (by decide +kernel) (by decide +kernel)

def s7 : Fin 7 → Fin 7 := ![4, 5, 0, 2, 3, 1, 6]
theorem w7 : ∃ L : Fin 7 → Fin 7 → Fin 7, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (7 : ℕ) * ((7 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 7) (by norm_num) s7 (by decide +kernel) (by decide +kernel)

def s10 : Fin 10 → Fin 10 := ![8, 5, 6, 3, 9, 7, 2, 0, 4, 1]
theorem w10 : ∃ L : Fin 10 → Fin 10 → Fin 10, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (10 : ℕ) * ((10 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 10) (by norm_num) s10 (by decide +kernel) (by decide +kernel)

def s13 : Fin 13 → Fin 13 := ![7, 8, 2, 0, 6, 9, 3, 5, 1, 11, 4, 10, 12]
theorem w13 : ∃ L : Fin 13 → Fin 13 → Fin 13, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (13 : ℕ) * ((13 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 13) (by norm_num) s13 (by decide +kernel) (by decide +kernel)

def s16 : Fin 16 → Fin 16 := ![14, 1, 9, 12, 0, 4, 2, 5, 13, 7, 11, 3, 10, 6, 8, 15]
theorem w16 : ∃ L : Fin 16 → Fin 16 → Fin 16, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (16 : ℕ) * ((16 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 16) (by norm_num) s16 (by decide +kernel) (by decide +kernel)

def s19 : Fin 19 → Fin 19 := ![17, 3, 13, 4, 5, 12, 14, 10, 8, 18, 9, 15, 1, 11, 7, 6, 0, 2, 16]
theorem w19 : ∃ L : Fin 19 → Fin 19 → Fin 19, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (19 : ℕ) * ((19 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 19) (by norm_num) s19 (by decide +kernel) (by decide +kernel)

def s22 : Fin 22 → Fin 22 := ![6, 2, 16, 3, 5, 8, 17, 20, 21, 0, 13, 14, 15, 4, 18, 7, 10, 9, 11, 12, 1, 19]
theorem w22 : ∃ L : Fin 22 → Fin 22 → Fin 22, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (22 : ℕ) * ((22 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 22) (by norm_num) s22 (by decide +kernel) (by decide +kernel)

def s25 : Fin 25 → Fin 25 := ![18, 6, 16, 10, 11, 23, 15, 21, 13, 20, 5, 0, 8, 3, 7, 12, 24, 1, 4, 17, 19, 9, 14, 2, 22]
theorem w25 : ∃ L : Fin 25 → Fin 25 → Fin 25, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (25 : ℕ) * ((25 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 25) (by norm_num) s25 (by decide +kernel) (by decide +kernel)

def s28 : Fin 28 → Fin 28 := ![17, 24, 2, 9, 15, 25, 4, 6, 8, 10, 21, 14, 18, 26, 22, 23, 12, 13, 16, 0, 20, 7, 27, 11, 3, 5, 19, 1]
theorem w28 : ∃ L : Fin 28 → Fin 28 → Fin 28, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (28 : ℕ) * ((28 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 28) (by norm_num) s28 (by decide +kernel) (by decide +kernel)

def s31 : Fin 31 → Fin 31 := ![15, 2, 11, 28, 10, 0, 24, 21, 13, 6, 23, 14, 17, 8, 12, 9, 7, 19, 25, 20, 4, 16, 5, 22, 27, 29, 30, 1, 26, 18, 3]
theorem w31 : ∃ L : Fin 31 → Fin 31 → Fin 31, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (31 : ℕ) * ((31 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 31) (by norm_num) s31 (by decide +kernel) (by decide +kernel)

def s34 : Fin 34 → Fin 34 := ![4, 1, 25, 21, 13, 31, 18, 8, 11, 26, 6, 23, 28, 33, 17, 16, 19, 29, 32, 2, 20, 15, 10, 0, 5, 3, 24, 12, 14, 27, 7, 30, 9, 22]
theorem w34 : ∃ L : Fin 34 → Fin 34 → Fin 34, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (34 : ℕ) * ((34 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 34) (by norm_num) s34 (by decide +kernel) (by decide +kernel)

def s37 : Fin 37 → Fin 37 := ![31, 18, 11, 17, 5, 28, 3, 1, 19, 36, 22, 23, 24, 27, 21, 34, 0, 13, 35, 33, 15, 2, 16, 10, 14, 32, 29, 25, 4, 30, 8, 26, 12, 7, 20, 6, 9]
theorem w37 : ∃ L : Fin 37 → Fin 37 → Fin 37, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (37 : ℕ) * ((37 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 37) (by norm_num) s37 (by decide +kernel) (by decide +kernel)

def s40 : Fin 40 → Fin 40 := ![19, 8, 0, 38, 20, 35, 1, 16, 7, 39, 25, 37, 34, 24, 32, 23, 13, 31, 11, 22, 2, 9, 27, 30, 26, 5, 3, 33, 18, 4, 17, 15, 12, 10, 36, 29, 14, 21, 28, 6]
theorem w40 : ∃ L : Fin 40 → Fin 40 → Fin 40, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (40 : ℕ) * ((40 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 40) (by norm_num) s40 (by decide +kernel) (by decide +kernel)

def s43 : Fin 43 → Fin 43 := ![6, 25, 24, 40, 4, 9, 37, 23, 21, 3, 16, 5, 12, 13, 1, 14, 30, 26, 15, 35, 27, 38, 42, 19, 2, 36, 11, 29, 18, 22, 33, 41, 17, 28, 0, 20, 7, 31, 34, 39, 8, 10, 32]
theorem w43 : ∃ L : Fin 43 → Fin 43 → Fin 43, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (43 : ℕ) * ((43 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 43) (by norm_num) s43 (by decide +kernel) (by decide +kernel)

def s46 : Fin 46 → Fin 46 := ![31, 44, 7, 45, 36, 42, 13, 8, 39, 27, 11, 1, 4, 15, 6, 40, 30, 5, 20, 37, 2, 29, 10, 24, 23, 43, 17, 34, 26, 0, 14, 3, 9, 41, 35, 22, 18, 19, 38, 21, 32, 33, 25, 12, 28, 16]
theorem w46 : ∃ L : Fin 46 → Fin 46 → Fin 46, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (46 : ℕ) * ((46 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 46) (by norm_num) s46 (by decide +kernel) (by decide +kernel)

def s49 : Fin 49 → Fin 49 := ![20, 15, 9, 31, 3, 8, 41, 18, 46, 4, 30, 29, 37, 19, 24, 25, 5, 10, 17, 13, 47, 33, 11, 22, 6, 42, 38, 12, 23, 27, 32, 0, 43, 36, 44, 28, 48, 1, 34, 21, 14, 45, 35, 26, 39, 40, 16, 7, 2]
theorem w49 : ∃ L : Fin 49 → Fin 49 → Fin 49, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (49 : ℕ) * ((49 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 49) (by norm_num) s49 (by decide +kernel) (by decide +kernel)

def s52 : Fin 52 → Fin 52 := ![20, 39, 41, 44, 51, 21, 40, 42, 29, 15, 2, 24, 16, 31, 8, 6, 23, 34, 11, 26, 28, 1, 33, 19, 14, 36, 35, 38, 13, 37, 12, 43, 7, 47, 0, 10, 22, 30, 50, 25, 3, 45, 32, 4, 18, 48, 46, 27, 49, 5, 9, 17]
theorem w52 : ∃ L : Fin 52 → Fin 52 → Fin 52, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (52 : ℕ) * ((52 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 52) (by norm_num) s52 (by decide +kernel) (by decide +kernel)

def s55 : Fin 55 → Fin 55 := ![46, 21, 22, 29, 43, 0, 32, 28, 30, 6, 38, 41, 31, 19, 17, 12, 40, 23, 33, 24, 25, 39, 37, 8, 15, 1, 27, 3, 16, 45, 9, 51, 54, 49, 36, 44, 2, 34, 18, 42, 48, 4, 47, 26, 5, 10, 52, 35, 14, 50, 11, 7, 20, 13, 53]
theorem w55 : ∃ L : Fin 55 → Fin 55 → Fin 55, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (55 : ℕ) * ((55 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 55) (by norm_num) s55 (by decide +kernel) (by decide +kernel)

def s58 : Fin 58 → Fin 58 := ![22, 29, 42, 30, 39, 11, 7, 27, 28, 36, 8, 37, 3, 53, 34, 56, 40, 49, 15, 26, 1, 6, 0, 51, 31, 23, 54, 24, 21, 45, 55, 25, 47, 52, 16, 44, 38, 32, 33, 19, 20, 48, 13, 43, 17, 5, 50, 9, 18, 12, 46, 41, 2, 4, 35, 57, 14, 10]
theorem w58 : ∃ L : Fin 58 → Fin 58 → Fin 58, OMA.S_aist_latin_square_imbalance_1_mod_3.IsLatin L ∧
    OMA.S_aist_latin_square_imbalance_1_mod_3.imbalance L = (4 * (58 : ℕ) * ((58 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 58) (by norm_num) s58 (by decide +kernel) (by decide +kernel)

end OMA.LatinH1

open OMA.LatinH1 in
theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> first | omega | assumption | skip
  all_goals first | exact w1 | skip
  all_goals first | exact w4 | skip
  all_goals first | exact w7 | skip
  all_goals first | exact w10 | skip
  all_goals first | exact w13 | skip
  all_goals first | exact w16 | skip
  all_goals first | exact w19 | skip
  all_goals first | exact w22 | skip
  all_goals first | exact w25 | skip
  all_goals first | exact w28 | skip
  all_goals first | exact w31 | skip
  all_goals first | exact w34 | skip
  all_goals first | exact w37 | skip
  all_goals first | exact w40 | skip
  all_goals first | exact w43 | skip
  all_goals first | exact w46 | skip
  all_goals first | exact w49 | skip
  all_goals first | exact w52 | skip
  all_goals first | exact w55 | skip
  all_goals first | exact w58 | skip
