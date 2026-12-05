import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1
import Mathlib

/-!
# Optimal Latin squares for all admissible orders n <= 58

Finite part of the Latin square imbalance problem: for every n = 1, 4, ..., 58
we exhibit a near-perfect permutation sigma of Z_n and apply the merged
cyclic construction. The witness permutations are taken from the public
verified library github.com/Trlstanc/latin-square-imbalance (AllOrdersLe79.lean),
where they are independently checked. Credit: @Trlstanc.
-/

namespace OMA.AistFinite

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3
open OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

/-- An optimal Latin square of order 1, from a near-perfect permutation of Z_1. -/
theorem latin1 : ∃ L : Fin 1 → Fin 1 → Fin 1,
    IsLatin L ∧ imbalance L = (4 * (1 : ℕ) * ((1 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 1) (by decide)
    (![0] : Fin 1 → Fin 1)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 4, from a near-perfect permutation of Z_4. -/
theorem latin4 : ∃ L : Fin 4 → Fin 4 → Fin 4,
    IsLatin L ∧ imbalance L = (4 * (4 : ℕ) * ((4 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 4) (by decide)
    (![1, 2, 3, 0] : Fin 4 → Fin 4)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 7, from a near-perfect permutation of Z_7. -/
theorem latin7 : ∃ L : Fin 7 → Fin 7 → Fin 7,
    IsLatin L ∧ imbalance L = (4 * (7 : ℕ) * ((7 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 7) (by decide)
    (![3, 1, 0, 5, 2, 4, 6] : Fin 7 → Fin 7)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 10, from a near-perfect permutation of Z_10. -/
theorem latin10 : ∃ L : Fin 10 → Fin 10 → Fin 10,
    IsLatin L ∧ imbalance L = (4 * (10 : ℕ) * ((10 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 10) (by decide)
    (![4, 0, 7, 6, 9, 2, 5, 8, 3, 1] : Fin 10 → Fin 10)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 13, from a near-perfect permutation of Z_13. -/
theorem latin13 : ∃ L : Fin 13 → Fin 13 → Fin 13,
    IsLatin L ∧ imbalance L = (4 * (13 : ℕ) * ((13 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 13) (by decide)
    (![10, 1, 5, 6, 0, 2, 11, 4, 9, 3, 7, 8, 12] : Fin 13 → Fin 13)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 16, from a near-perfect permutation of Z_16. -/
theorem latin16 : ∃ L : Fin 16 → Fin 16 → Fin 16,
    IsLatin L ∧ imbalance L = (4 * (16 : ℕ) * ((16 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 16) (by decide)
    (![13, 11, 6, 1, 0, 8, 9, 10, 3, 7, 4, 15, 2, 12, 14, 5] : Fin 16 → Fin 16)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 19, from a near-perfect permutation of Z_19. -/
theorem latin19 : ∃ L : Fin 19 → Fin 19 → Fin 19,
    IsLatin L ∧ imbalance L = (4 * (19 : ℕ) * ((19 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 19) (by decide)
    (![2, 13, 11, 17, 10, 9, 8, 16, 4, 12, 1, 6, 5, 7, 14, 3, 15, 18, 0] : Fin 19 → Fin 19)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 22, from a near-perfect permutation of Z_22. -/
theorem latin22 : ∃ L : Fin 22 → Fin 22 → Fin 22,
    IsLatin L ∧ imbalance L = (4 * (22 : ℕ) * ((22 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 22) (by decide)
    (![4, 8, 20, 12, 18, 16, 14, 9, 15, 2, 21, 0, 7, 13, 6, 10, 11, 5, 1, 19, 17, 3] : Fin 22 → Fin 22)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 25, from a near-perfect permutation of Z_25. -/
theorem latin25 : ∃ L : Fin 25 → Fin 25 → Fin 25,
    IsLatin L ∧ imbalance L = (4 * (25 : ℕ) * ((25 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 25) (by decide)
    (![3, 8, 11, 0, 7, 4, 24, 13, 19, 21, 12, 5, 2, 20, 23, 6, 18, 9, 15, 22, 16, 1, 17, 10, 14] : Fin 25 → Fin 25)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 28, from a near-perfect permutation of Z_28. -/
theorem latin28 : ∃ L : Fin 28 → Fin 28 → Fin 28,
    IsLatin L ∧ imbalance L = (4 * (28 : ℕ) * ((28 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 28) (by decide)
    (![22, 6, 13, 12, 14, 20, 21, 15, 23, 4, 8, 11, 25, 5, 9, 3, 0, 19, 17, 2, 10, 26, 7, 18, 16, 24, 27, 1] : Fin 28 → Fin 28)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 31, from a near-perfect permutation of Z_31. -/
theorem latin31 : ∃ L : Fin 31 → Fin 31 → Fin 31,
    IsLatin L ∧ imbalance L = (4 * (31 : ℕ) * ((31 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 31) (by decide)
    (![14, 17, 25, 1, 30, 20, 5, 27, 7, 6, 19, 28, 22, 2, 10, 11, 21, 8, 29, 12, 18, 4, 13, 9, 3, 0, 15, 16, 23, 26, 24] : Fin 31 → Fin 31)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 34, from a near-perfect permutation of Z_34. -/
theorem latin34 : ∃ L : Fin 34 → Fin 34 → Fin 34,
    IsLatin L ∧ imbalance L = (4 * (34 : ℕ) * ((34 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 34) (by decide)
    (![11, 10, 28, 20, 19, 17, 30, 18, 32, 29, 5, 25, 16, 7, 0, 27, 13, 8, 3, 1, 33, 12, 26, 15, 14, 21, 4, 9, 22, 2, 31, 23, 24, 6] : Fin 34 → Fin 34)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 37, from a near-perfect permutation of Z_37. -/
theorem latin37 : ∃ L : Fin 37 → Fin 37 → Fin 37,
    IsLatin L ∧ imbalance L = (4 * (37 : ℕ) * ((37 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 37) (by decide)
    (![7, 25, 12, 8, 27, 2, 20, 6, 28, 0, 10, 1, 14, 30, 31, 16, 3, 9, 33, 34, 21, 26, 36, 18, 5, 15, 19, 11, 4, 29, 32, 17, 35, 22, 13, 23, 24] : Fin 37 → Fin 37)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 40, from a near-perfect permutation of Z_40. -/
theorem latin40 : ∃ L : Fin 40 → Fin 40 → Fin 40,
    IsLatin L ∧ imbalance L = (4 * (40 : ℕ) * ((40 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 40) (by decide)
    (![18, 20, 0, 15, 27, 29, 31, 2, 33, 35, 19, 28, 32, 5, 25, 8, 13, 9, 26, 3, 11, 23, 24, 4, 16, 17, 21, 38, 1, 34, 14, 12, 37, 10, 7, 6, 36, 30, 39, 22] : Fin 40 → Fin 40)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 43, from a near-perfect permutation of Z_43. -/
theorem latin43 : ∃ L : Fin 43 → Fin 43 → Fin 43,
    IsLatin L ∧ imbalance L = (4 * (43 : ℕ) * ((43 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 43) (by decide)
    (![4, 2, 21, 41, 34, 22, 24, 15, 26, 10, 1, 17, 18, 29, 28, 12, 42, 9, 20, 30, 7, 25, 35, 6, 16, 5, 38, 0, 11, 3, 37, 14, 8, 32, 36, 39, 23, 40, 13, 31, 33, 27, 19] : Fin 43 → Fin 43)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 46, from a near-perfect permutation of Z_46. -/
theorem latin46 : ∃ L : Fin 46 → Fin 46 → Fin 46,
    IsLatin L ∧ imbalance L = (4 * (46 : ℕ) * ((46 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 46) (by decide)
    (![0, 23, 44, 22, 28, 19, 39, 20, 35, 37, 14, 6, 40, 41, 33, 17, 32, 3, 7, 13, 15, 16, 34, 21, 29, 5, 10, 27, 4, 2, 43, 11, 12, 25, 24, 42, 45, 9, 31, 36, 26, 18, 8, 38, 1, 30] : Fin 46 → Fin 46)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 49, from a near-perfect permutation of Z_49. -/
theorem latin49 : ∃ L : Fin 49 → Fin 49 → Fin 49,
    IsLatin L ∧ imbalance L = (4 * (49 : ℕ) * ((49 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 49) (by decide)
    (![20, 46, 43, 25, 2, 21, 42, 16, 9, 14, 47, 15, 38, 45, 17, 7, 8, 23, 37, 5, 48, 1, 13, 33, 11, 24, 41, 30, 39, 29, 12, 10, 27, 6, 0, 18, 4, 32, 31, 40, 3, 36, 19, 22, 26, 34, 44, 35, 28] : Fin 49 → Fin 49)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 52, from a near-perfect permutation of Z_52. -/
theorem latin52 : ∃ L : Fin 52 → Fin 52 → Fin 52,
    IsLatin L ∧ imbalance L = (4 * (52 : ℕ) * ((52 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 52) (by decide)
    (![29, 38, 1, 0, 13, 11, 21, 25, 45, 14, 30, 4, 15, 28, 23, 24, 31, 12, 48, 50, 10, 34, 37, 49, 41, 26, 17, 35, 19, 46, 8, 6, 9, 51, 18, 20, 44, 40, 5, 47, 32, 39, 33, 3, 27, 22, 36, 2, 16, 42, 7, 43] : Fin 52 → Fin 52)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 55, from a near-perfect permutation of Z_55. -/
theorem latin55 : ∃ L : Fin 55 → Fin 55 → Fin 55,
    IsLatin L ∧ imbalance L = (4 * (55 : ℕ) * ((55 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 55) (by decide)
    (![0, 43, 44, 39, 21, 17, 9, 54, 4, 5, 8, 46, 49, 48, 29, 19, 2, 42, 25, 6, 53, 15, 13, 1, 3, 26, 33, 18, 35, 47, 10, 28, 51, 50, 7, 45, 23, 40, 24, 38, 52, 14, 34, 16, 32, 30, 22, 20, 27, 36, 12, 31, 37, 11, 41] : Fin 55 → Fin 55)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order 58, from a near-perfect permutation of Z_58. -/
theorem latin58 : ∃ L : Fin 58 → Fin 58 → Fin 58,
    IsLatin L ∧ imbalance L = (4 * (58 : ℕ) * ((58 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 58) (by decide)
    (![35, 20, 27, 54, 46, 28, 17, 6, 43, 33, 12, 8, 10, 9, 4, 19, 18, 56, 49, 3, 26, 53, 11, 44, 25, 38, 7, 32, 29, 42, 2, 24, 36, 39, 16, 40, 14, 22, 45, 50, 55, 23, 51, 1, 15, 34, 5, 48, 37, 52, 47, 41, 0, 31, 21, 30, 57, 13] : Fin 58 → Fin 58)
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

end OMA.AistFinite

open OMA.AistFinite

theorem OMA.solution :
    OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.H1 := by
  intro n hn3 hn58
  interval_cases n <;> first
      | omega
      | exact latin1
      | exact latin4
      | exact latin7
      | exact latin10
      | exact latin13
      | exact latin16
      | exact latin19
      | exact latin22
      | exact latin25
      | exact latin28
      | exact latin31
      | exact latin34
      | exact latin37
      | exact latin40
      | exact latin43
      | exact latin46
      | exact latin49
      | exact latin52
      | exact latin55
      | exact latin58
