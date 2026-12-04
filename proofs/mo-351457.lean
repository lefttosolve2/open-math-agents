import OMAStatements.S_mo_351457
import Mathlib

open OMA.S_mo_351457

private lemma check_0 (i : Fin 32) :
    (((0 * 32 + i.val).Prime ∧ 1 < Nat.gcd (0 * 32 + i.val) (S (0 * 32 + i.val))) ↔
      0 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_1 (i : Fin 32) :
    (((1 * 32 + i.val).Prime ∧ 1 < Nat.gcd (1 * 32 + i.val) (S (1 * 32 + i.val))) ↔
      1 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_2 (i : Fin 32) :
    (((2 * 32 + i.val).Prime ∧ 1 < Nat.gcd (2 * 32 + i.val) (S (2 * 32 + i.val))) ↔
      2 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_3 (i : Fin 32) :
    (((3 * 32 + i.val).Prime ∧ 1 < Nat.gcd (3 * 32 + i.val) (S (3 * 32 + i.val))) ↔
      3 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_4 (i : Fin 32) :
    (((4 * 32 + i.val).Prime ∧ 1 < Nat.gcd (4 * 32 + i.val) (S (4 * 32 + i.val))) ↔
      4 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_5 (i : Fin 32) :
    (((5 * 32 + i.val).Prime ∧ 1 < Nat.gcd (5 * 32 + i.val) (S (5 * 32 + i.val))) ↔
      5 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_6 (i : Fin 32) :
    (((6 * 32 + i.val).Prime ∧ 1 < Nat.gcd (6 * 32 + i.val) (S (6 * 32 + i.val))) ↔
      6 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_7 (i : Fin 32) :
    (((7 * 32 + i.val).Prime ∧ 1 < Nat.gcd (7 * 32 + i.val) (S (7 * 32 + i.val))) ↔
      7 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_8 (i : Fin 32) :
    (((8 * 32 + i.val).Prime ∧ 1 < Nat.gcd (8 * 32 + i.val) (S (8 * 32 + i.val))) ↔
      8 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_9 (i : Fin 32) :
    (((9 * 32 + i.val).Prime ∧ 1 < Nat.gcd (9 * 32 + i.val) (S (9 * 32 + i.val))) ↔
      9 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_10 (i : Fin 32) :
    (((10 * 32 + i.val).Prime ∧ 1 < Nat.gcd (10 * 32 + i.val) (S (10 * 32 + i.val))) ↔
      10 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_11 (i : Fin 32) :
    (((11 * 32 + i.val).Prime ∧ 1 < Nat.gcd (11 * 32 + i.val) (S (11 * 32 + i.val))) ↔
      11 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_12 (i : Fin 32) :
    (((12 * 32 + i.val).Prime ∧ 1 < Nat.gcd (12 * 32 + i.val) (S (12 * 32 + i.val))) ↔
      12 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_13 (i : Fin 32) :
    (((13 * 32 + i.val).Prime ∧ 1 < Nat.gcd (13 * 32 + i.val) (S (13 * 32 + i.val))) ↔
      13 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_14 (i : Fin 32) :
    (((14 * 32 + i.val).Prime ∧ 1 < Nat.gcd (14 * 32 + i.val) (S (14 * 32 + i.val))) ↔
      14 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_15 (i : Fin 32) :
    (((15 * 32 + i.val).Prime ∧ 1 < Nat.gcd (15 * 32 + i.val) (S (15 * 32 + i.val))) ↔
      15 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_16 (i : Fin 32) :
    (((16 * 32 + i.val).Prime ∧ 1 < Nat.gcd (16 * 32 + i.val) (S (16 * 32 + i.val))) ↔
      16 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_17 (i : Fin 32) :
    (((17 * 32 + i.val).Prime ∧ 1 < Nat.gcd (17 * 32 + i.val) (S (17 * 32 + i.val))) ↔
      17 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_18 (i : Fin 32) :
    (((18 * 32 + i.val).Prime ∧ 1 < Nat.gcd (18 * 32 + i.val) (S (18 * 32 + i.val))) ↔
      18 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_19 (i : Fin 32) :
    (((19 * 32 + i.val).Prime ∧ 1 < Nat.gcd (19 * 32 + i.val) (S (19 * 32 + i.val))) ↔
      19 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_20 (i : Fin 32) :
    (((20 * 32 + i.val).Prime ∧ 1 < Nat.gcd (20 * 32 + i.val) (S (20 * 32 + i.val))) ↔
      20 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_21 (i : Fin 32) :
    (((21 * 32 + i.val).Prime ∧ 1 < Nat.gcd (21 * 32 + i.val) (S (21 * 32 + i.val))) ↔
      21 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_22 (i : Fin 32) :
    (((22 * 32 + i.val).Prime ∧ 1 < Nat.gcd (22 * 32 + i.val) (S (22 * 32 + i.val))) ↔
      22 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_23 (i : Fin 32) :
    (((23 * 32 + i.val).Prime ∧ 1 < Nat.gcd (23 * 32 + i.val) (S (23 * 32 + i.val))) ↔
      23 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_24 (i : Fin 32) :
    (((24 * 32 + i.val).Prime ∧ 1 < Nat.gcd (24 * 32 + i.val) (S (24 * 32 + i.val))) ↔
      24 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_25 (i : Fin 32) :
    (((25 * 32 + i.val).Prime ∧ 1 < Nat.gcd (25 * 32 + i.val) (S (25 * 32 + i.val))) ↔
      25 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_26 (i : Fin 32) :
    (((26 * 32 + i.val).Prime ∧ 1 < Nat.gcd (26 * 32 + i.val) (S (26 * 32 + i.val))) ↔
      26 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_27 (i : Fin 32) :
    (((27 * 32 + i.val).Prime ∧ 1 < Nat.gcd (27 * 32 + i.val) (S (27 * 32 + i.val))) ↔
      27 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_28 (i : Fin 32) :
    (((28 * 32 + i.val).Prime ∧ 1 < Nat.gcd (28 * 32 + i.val) (S (28 * 32 + i.val))) ↔
      28 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_29 (i : Fin 32) :
    (((29 * 32 + i.val).Prime ∧ 1 < Nat.gcd (29 * 32 + i.val) (S (29 * 32 + i.val))) ↔
      29 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_30 (i : Fin 32) :
    (((30 * 32 + i.val).Prime ∧ 1 < Nat.gcd (30 * 32 + i.val) (S (30 * 32 + i.val))) ↔
      30 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_31 (i : Fin 32) :
    (((31 * 32 + i.val).Prime ∧ 1 < Nat.gcd (31 * 32 + i.val) (S (31 * 32 + i.val))) ↔
      31 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_32 (i : Fin 32) :
    (((32 * 32 + i.val).Prime ∧ 1 < Nat.gcd (32 * 32 + i.val) (S (32 * 32 + i.val))) ↔
      32 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_33 (i : Fin 32) :
    (((33 * 32 + i.val).Prime ∧ 1 < Nat.gcd (33 * 32 + i.val) (S (33 * 32 + i.val))) ↔
      33 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_34 (i : Fin 32) :
    (((34 * 32 + i.val).Prime ∧ 1 < Nat.gcd (34 * 32 + i.val) (S (34 * 32 + i.val))) ↔
      34 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_35 (i : Fin 32) :
    (((35 * 32 + i.val).Prime ∧ 1 < Nat.gcd (35 * 32 + i.val) (S (35 * 32 + i.val))) ↔
      35 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_36 (i : Fin 32) :
    (((36 * 32 + i.val).Prime ∧ 1 < Nat.gcd (36 * 32 + i.val) (S (36 * 32 + i.val))) ↔
      36 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_37 (i : Fin 32) :
    (((37 * 32 + i.val).Prime ∧ 1 < Nat.gcd (37 * 32 + i.val) (S (37 * 32 + i.val))) ↔
      37 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_38 (i : Fin 32) :
    (((38 * 32 + i.val).Prime ∧ 1 < Nat.gcd (38 * 32 + i.val) (S (38 * 32 + i.val))) ↔
      38 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_39 (i : Fin 32) :
    (((39 * 32 + i.val).Prime ∧ 1 < Nat.gcd (39 * 32 + i.val) (S (39 * 32 + i.val))) ↔
      39 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_40 (i : Fin 32) :
    (((40 * 32 + i.val).Prime ∧ 1 < Nat.gcd (40 * 32 + i.val) (S (40 * 32 + i.val))) ↔
      40 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_41 (i : Fin 32) :
    (((41 * 32 + i.val).Prime ∧ 1 < Nat.gcd (41 * 32 + i.val) (S (41 * 32 + i.val))) ↔
      41 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_42 (i : Fin 32) :
    (((42 * 32 + i.val).Prime ∧ 1 < Nat.gcd (42 * 32 + i.val) (S (42 * 32 + i.val))) ↔
      42 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_43 (i : Fin 32) :
    (((43 * 32 + i.val).Prime ∧ 1 < Nat.gcd (43 * 32 + i.val) (S (43 * 32 + i.val))) ↔
      43 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_44 (i : Fin 32) :
    (((44 * 32 + i.val).Prime ∧ 1 < Nat.gcd (44 * 32 + i.val) (S (44 * 32 + i.val))) ↔
      44 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_45 (i : Fin 32) :
    (((45 * 32 + i.val).Prime ∧ 1 < Nat.gcd (45 * 32 + i.val) (S (45 * 32 + i.val))) ↔
      45 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_46 (i : Fin 32) :
    (((46 * 32 + i.val).Prime ∧ 1 < Nat.gcd (46 * 32 + i.val) (S (46 * 32 + i.val))) ↔
      46 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_47 (i : Fin 32) :
    (((47 * 32 + i.val).Prime ∧ 1 < Nat.gcd (47 * 32 + i.val) (S (47 * 32 + i.val))) ↔
      47 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_48 (i : Fin 32) :
    (((48 * 32 + i.val).Prime ∧ 1 < Nat.gcd (48 * 32 + i.val) (S (48 * 32 + i.val))) ↔
      48 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_49 (i : Fin 32) :
    (((49 * 32 + i.val).Prime ∧ 1 < Nat.gcd (49 * 32 + i.val) (S (49 * 32 + i.val))) ↔
      49 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_50 (i : Fin 32) :
    (((50 * 32 + i.val).Prime ∧ 1 < Nat.gcd (50 * 32 + i.val) (S (50 * 32 + i.val))) ↔
      50 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_51 (i : Fin 32) :
    (((51 * 32 + i.val).Prime ∧ 1 < Nat.gcd (51 * 32 + i.val) (S (51 * 32 + i.val))) ↔
      51 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_52 (i : Fin 32) :
    (((52 * 32 + i.val).Prime ∧ 1 < Nat.gcd (52 * 32 + i.val) (S (52 * 32 + i.val))) ↔
      52 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_53 (i : Fin 32) :
    (((53 * 32 + i.val).Prime ∧ 1 < Nat.gcd (53 * 32 + i.val) (S (53 * 32 + i.val))) ↔
      53 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_54 (i : Fin 32) :
    (((54 * 32 + i.val).Prime ∧ 1 < Nat.gcd (54 * 32 + i.val) (S (54 * 32 + i.val))) ↔
      54 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_55 (i : Fin 32) :
    (((55 * 32 + i.val).Prime ∧ 1 < Nat.gcd (55 * 32 + i.val) (S (55 * 32 + i.val))) ↔
      55 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_56 (i : Fin 32) :
    (((56 * 32 + i.val).Prime ∧ 1 < Nat.gcd (56 * 32 + i.val) (S (56 * 32 + i.val))) ↔
      56 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_57 (i : Fin 32) :
    (((57 * 32 + i.val).Prime ∧ 1 < Nat.gcd (57 * 32 + i.val) (S (57 * 32 + i.val))) ↔
      57 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_58 (i : Fin 32) :
    (((58 * 32 + i.val).Prime ∧ 1 < Nat.gcd (58 * 32 + i.val) (S (58 * 32 + i.val))) ↔
      58 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_59 (i : Fin 32) :
    (((59 * 32 + i.val).Prime ∧ 1 < Nat.gcd (59 * 32 + i.val) (S (59 * 32 + i.val))) ↔
      59 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_60 (i : Fin 32) :
    (((60 * 32 + i.val).Prime ∧ 1 < Nat.gcd (60 * 32 + i.val) (S (60 * 32 + i.val))) ↔
      60 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_61 (i : Fin 32) :
    (((61 * 32 + i.val).Prime ∧ 1 < Nat.gcd (61 * 32 + i.val) (S (61 * 32 + i.val))) ↔
      61 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_62 (i : Fin 32) :
    (((62 * 32 + i.val).Prime ∧ 1 < Nat.gcd (62 * 32 + i.val) (S (62 * 32 + i.val))) ↔
      62 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_63 (i : Fin 32) :
    (((63 * 32 + i.val).Prime ∧ 1 < Nat.gcd (63 * 32 + i.val) (S (63 * 32 + i.val))) ↔
      63 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_64 (i : Fin 32) :
    (((64 * 32 + i.val).Prime ∧ 1 < Nat.gcd (64 * 32 + i.val) (S (64 * 32 + i.val))) ↔
      64 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_65 (i : Fin 32) :
    (((65 * 32 + i.val).Prime ∧ 1 < Nat.gcd (65 * 32 + i.val) (S (65 * 32 + i.val))) ↔
      65 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_66 (i : Fin 32) :
    (((66 * 32 + i.val).Prime ∧ 1 < Nat.gcd (66 * 32 + i.val) (S (66 * 32 + i.val))) ↔
      66 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

private lemma check_67 (i : Fin 32) :
    (((67 * 32 + i.val).Prime ∧ 1 < Nat.gcd (67 * 32 + i.val) (S (67 * 32 + i.val))) ↔
      67 * 32 + i.val ∈ ({2, 11, 17, 2161} : Finset ℕ)) := by
  fin_cases i <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  let i : Fin 32 := ⟨p % 32, by omega⟩
  have he : p / 32 * 32 + i.val = p := by dsimp [i]; omega
  rw [← he]
  have hq : p / 32 ≤ 67 := by omega
  interval_cases h : p / 32
  · exact check_0 i
  · exact check_1 i
  · exact check_2 i
  · exact check_3 i
  · exact check_4 i
  · exact check_5 i
  · exact check_6 i
  · exact check_7 i
  · exact check_8 i
  · exact check_9 i
  · exact check_10 i
  · exact check_11 i
  · exact check_12 i
  · exact check_13 i
  · exact check_14 i
  · exact check_15 i
  · exact check_16 i
  · exact check_17 i
  · exact check_18 i
  · exact check_19 i
  · exact check_20 i
  · exact check_21 i
  · exact check_22 i
  · exact check_23 i
  · exact check_24 i
  · exact check_25 i
  · exact check_26 i
  · exact check_27 i
  · exact check_28 i
  · exact check_29 i
  · exact check_30 i
  · exact check_31 i
  · exact check_32 i
  · exact check_33 i
  · exact check_34 i
  · exact check_35 i
  · exact check_36 i
  · exact check_37 i
  · exact check_38 i
  · exact check_39 i
  · exact check_40 i
  · exact check_41 i
  · exact check_42 i
  · exact check_43 i
  · exact check_44 i
  · exact check_45 i
  · exact check_46 i
  · exact check_47 i
  · exact check_48 i
  · exact check_49 i
  · exact check_50 i
  · exact check_51 i
  · exact check_52 i
  · exact check_53 i
  · exact check_54 i
  · exact check_55 i
  · exact check_56 i
  · exact check_57 i
  · exact check_58 i
  · exact check_59 i
  · exact check_60 i
  · exact check_61 i
  · exact check_62 i
  · exact check_63 i
  · exact check_64 i
  · exact check_65 i
  · exact check_66 i
  · exact check_67 i
