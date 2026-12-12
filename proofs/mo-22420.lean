import OMAStatements.S_mo_22420
import Mathlib
open OMA.S_mo_22420

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_1_0 :
    (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 0)).det =
      (H 1 0 0 0).det := by
  have hA : (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 0)) =
      !![1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 1 0 0 0 =
      !![1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_1_1 :
    (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 1)).det =
      (H 1 0 1 0).det := by
  have hA : (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 1)) =
      !![0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 1 0 1 0 =
      !![0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_1_2 :
    (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 2)).det =
      (H 1 0 2 0).det := by
  have hA : (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 2)) =
      !![1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 1 0 2 0 =
      !![1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_1_3 :
    (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 3)).det =
      (H 1 0 3 0).det := by
  have hA : (Matrix.of fun (i j : Fin 1) => a ((i : ℕ) + j + 3)) =
      !![0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 1 0 3 0 =
      !![0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_2_0 :
    (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 0)).det =
      (H 2 0 0 0).det := by
  have hA : (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 0)) =
      !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 2 0 0 0 =
      !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_2_1 :
    (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 1)).det =
      (H 2 0 1 0).det := by
  have hA : (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 1)) =
      !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 2 0 1 0 =
      !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_2_2 :
    (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 2)).det =
      (H 2 0 2 0).det := by
  have hA : (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 2)) =
      !![1, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 2 0 2 0 =
      !![1, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_2_3 :
    (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 3)).det =
      (H 2 0 3 0).det := by
  have hA : (Matrix.of fun (i j : Fin 2) => a ((i : ℕ) + j + 3)) =
      !![0, 2; 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 2 0 3 0 =
      !![0, 2; 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_3_0 :
    (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 0)).det =
      (H 3 0 0 0).det := by
  have hA : (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 0)) =
      !![1, 0, 1; 0, 1, 0; 1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 3 0 0 0 =
      !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_3_1 :
    (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 1)).det =
      (H 3 0 1 0).det := by
  have hA : (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 1)) =
      !![0, 1, 0; 1, 0, 2; 0, 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 3 0 1 0 =
      !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_3_2 :
    (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 2)).det =
      (H 3 0 2 0).det := by
  have hA : (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 2)) =
      !![1, 0, 2; 0, 2, 0; 2, 0, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 3 0 2 0 =
      !![1, 0, 1; 0, 2, 0; 1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_3_3 :
    (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 3)).det =
      (H 3 0 3 0).det := by
  have hA : (Matrix.of fun (i j : Fin 3) => a ((i : ℕ) + j + 3)) =
      !![0, 2, 0; 2, 0, 5; 0, 5, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 3 0 3 0 =
      !![0, 2, 0; 2, 0, 3; 0, 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_4_0 :
    (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 0)).det =
      (H 4 0 0 0).det := by
  have hA : (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 0)) =
      !![1, 0, 1, 0; 0, 1, 0, 2; 1, 0, 2, 0; 0, 2, 0, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 4 0 0 0 =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_4_1 :
    (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 1)).det =
      (H 4 0 1 0).det := by
  have hA : (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 1)) =
      !![0, 1, 0, 2; 1, 0, 2, 0; 0, 2, 0, 5; 2, 0, 5, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 4 0 1 0 =
      !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_4_2 :
    (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 2)).det =
      (H 4 0 2 0).det := by
  have hA : (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 2)) =
      !![1, 0, 2, 0; 0, 2, 0, 5; 2, 0, 5, 0; 0, 5, 0, 14] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 4 0 2 0 =
      !![1, 0, 1, 0; 0, 2, 0, 1; 1, 0, 2, 0; 0, 1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private lemma case_4_3 :
    (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 3)).det =
      (H 4 0 3 0).det := by
  have hA : (Matrix.of fun (i j : Fin 4) => a ((i : ℕ) + j + 3)) =
      !![0, 2, 0, 5; 2, 0, 5, 0; 0, 5, 0, 14; 5, 0, 14, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have hH : H 4 0 3 0 =
      !![0, 2, 0, 1; 2, 0, 3, 0; 0, 3, 0, 3; 1, 0, 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hA, hH]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  have hp_bound : p < 4 := Finset.mem_range.mp hp
  interval_cases n <;> interval_cases p
  all_goals
    first
    | exact case_1_0
    | exact case_1_1
    | exact case_1_2
    | exact case_1_3
    | exact case_2_0
    | exact case_2_1
    | exact case_2_2
    | exact case_2_3
    | exact case_3_0
    | exact case_3_1
    | exact case_3_2
    | exact case_3_3
    | exact case_4_0
    | exact case_4_1
    | exact case_4_2
    | exact case_4_3
