import OMAStatements.S_mo_488028
import Mathlib

open Polynomial

theorem OMA.S488028_cubic (a b c d e f : ℂ) :
    (C a * X - C b) * (C c * X - C d) * (C e * X - C f) =
      C (a * c * e) * X ^ 3 + C (-(a * c * f + a * d * e + b * c * e)) * X ^ 2
        + C (a * d * f + b * c * f + b * d * e) * X + C (-(b * d * f)) := by
  simp only [map_mul, map_neg, map_add]
  ring

theorem OMA.S488028_c0 (a b c d e f : ℂ) :
    ((C a * X - C b) * (C c * X - C d) * (C e * X - C f)).coeff ((0 : Fin 4) : ℕ) = -(b * d * f) := by
  rw [OMA.S488028_cubic]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.S488028_c1 (a b c d e f : ℂ) :
    ((C a * X - C b) * (C c * X - C d) * (C e * X - C f)).coeff ((1 : Fin 4) : ℕ) = a * d * f + b * c * f + b * d * e := by
  rw [OMA.S488028_cubic]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.S488028_c2 (a b c d e f : ℂ) :
    ((C a * X - C b) * (C c * X - C d) * (C e * X - C f)).coeff ((2 : Fin 4) : ℕ) = -(a * c * f + a * d * e + b * c * e) := by
  rw [OMA.S488028_cubic]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.S488028_c3 (a b c d e f : ℂ) :
    ((C a * X - C b) * (C c * X - C d) * (C e * X - C f)).coeff ((3 : Fin 4) : ℕ) = a * c * e := by
  rw [OMA.S488028_cubic]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

theorem OMA.S488028_det4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 := by
  have s4_0_0 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide
  have s4_0_1 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have s4_0_2 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have s4_1_0 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s4_1_1 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have s4_1_2 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have s4_2_0 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s4_2_1 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have s4_2_2 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have s4_3_0 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s4_3_1 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have s4_3_2 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, s4_0_0, s4_0_1, s4_0_2, s4_1_0, s4_1_1, s4_1_2, s4_2_0, s4_2_1, s4_2_2, s4_3_0, s4_3_1, s4_3_2]
  ring

theorem OMA.S488028_pp0 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pp u v 0 = (C (u 0 1) * X - C (v 0 1)) * (C (u 0 2) * X - C (v 0 2)) * (C (u 0 3) * X - C (v 0 3)) := by
  simp [OMA.S_mo_488028.pp, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pp1 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pp u v 1 = (C (u 1 0) * X - C (v 1 0)) * (C (u 1 2) * X - C (v 1 2)) * (C (u 1 3) * X - C (v 1 3)) := by
  simp [OMA.S_mo_488028.pp, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pp2 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pp u v 2 = (C (u 2 0) * X - C (v 2 0)) * (C (u 2 1) * X - C (v 2 1)) * (C (u 2 3) * X - C (v 2 3)) := by
  simp [OMA.S_mo_488028.pp, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pp3 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pp u v 3 = (C (u 3 0) * X - C (v 3 0)) * (C (u 3 1) * X - C (v 3 1)) * (C (u 3 2) * X - C (v 3 2)) := by
  simp [OMA.S_mo_488028.pp, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pt0 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pt u v 0 = (C (u 1 0) * X - C (v 1 0)) * (C (u 2 0) * X - C (v 2 0)) * (C (u 3 0) * X - C (v 3 0)) := by
  simp [OMA.S_mo_488028.pt, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pt1 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pt u v 1 = (C (u 0 1) * X - C (v 0 1)) * (C (u 2 1) * X - C (v 2 1)) * (C (u 3 1) * X - C (v 3 1)) := by
  simp [OMA.S_mo_488028.pt, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pt2 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pt u v 2 = (C (u 0 2) * X - C (v 0 2)) * (C (u 1 2) * X - C (v 1 2)) * (C (u 3 2) * X - C (v 3 2)) := by
  simp [OMA.S_mo_488028.pt, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_pt3 (u v : Fin 4 → Fin 4 → ℂ) :
    OMA.S_mo_488028.pt u v 3 = (C (u 0 3) * X - C (v 0 3)) * (C (u 1 3) * X - C (v 1 3)) * (C (u 2 3) * X - C (v 2 3)) := by
  simp [OMA.S_mo_488028.pt, OMA.S_mo_488028.lin, Fin.prod_univ_four]

theorem OMA.S488028_t0 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 1 0 0 2 * OMA.S_mo_488028.Cr u v 2 1 1 3 * OMA.S_mo_488028.Cr u v 0 3 3 2) * OMA.S_mo_488028.beta u v = -(OMA.S_mo_488028.dt u v 1 0 0 2 * OMA.S_mo_488028.dt u v 0 1 2 0 * OMA.S_mo_488028.dt u v 2 1 1 3 * OMA.S_mo_488028.dt u v 1 2 3 1 * OMA.S_mo_488028.dt u v 0 3 3 2 * OMA.S_mo_488028.dt u v 3 0 2 3) := by
  have h10 := h 1 0 (by decide)
  have h02 := h 0 2 (by decide)
  have h21 := h 2 1 (by decide)
  have h13 := h 1 3 (by decide)
  have h03 := h 0 3 (by decide)
  have h32 := h 3 2 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t1 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 1 0 0 2 * OMA.S_mo_488028.Cr u v 1 2 2 3 * OMA.S_mo_488028.Cr u v 0 3 3 1) * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.dt u v 1 0 0 2 * OMA.S_mo_488028.dt u v 0 1 2 0 * OMA.S_mo_488028.dt u v 1 2 2 3 * OMA.S_mo_488028.dt u v 2 1 3 2 * OMA.S_mo_488028.dt u v 0 3 3 1 * OMA.S_mo_488028.dt u v 3 0 1 3) := by
  have h10 := h 1 0 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  have h23 := h 2 3 (by decide)
  have h03 := h 0 3 (by decide)
  have h31 := h 3 1 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t2 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 1 0 0 3 * OMA.S_mo_488028.Cr u v 2 1 1 3 * OMA.S_mo_488028.Cr u v 0 2 2 3) * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.dt u v 1 0 0 3 * OMA.S_mo_488028.dt u v 0 1 3 0 * OMA.S_mo_488028.dt u v 2 1 1 3 * OMA.S_mo_488028.dt u v 1 2 3 1 * OMA.S_mo_488028.dt u v 0 2 2 3 * OMA.S_mo_488028.dt u v 2 0 3 2) := by
  have h10 := h 1 0 (by decide)
  have h03 := h 0 3 (by decide)
  have h21 := h 2 1 (by decide)
  have h13 := h 1 3 (by decide)
  have h02 := h 0 2 (by decide)
  have h23 := h 2 3 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t3 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 1 0 0 3 * OMA.S_mo_488028.Cr u v 0 2 2 1 * OMA.S_mo_488028.Cr u v 1 3 3 2) * OMA.S_mo_488028.beta u v = -(OMA.S_mo_488028.dt u v 1 0 0 3 * OMA.S_mo_488028.dt u v 0 1 3 0 * OMA.S_mo_488028.dt u v 0 2 2 1 * OMA.S_mo_488028.dt u v 2 0 1 2 * OMA.S_mo_488028.dt u v 1 3 3 2 * OMA.S_mo_488028.dt u v 3 1 2 3) := by
  have h10 := h 1 0 (by decide)
  have h03 := h 0 3 (by decide)
  have h02 := h 0 2 (by decide)
  have h21 := h 2 1 (by decide)
  have h13 := h 1 3 (by decide)
  have h32 := h 3 2 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t4 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 2 0 0 3 * OMA.S_mo_488028.Cr u v 0 1 1 2 * OMA.S_mo_488028.Cr u v 1 3 3 2) * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.dt u v 2 0 0 3 * OMA.S_mo_488028.dt u v 0 2 3 0 * OMA.S_mo_488028.dt u v 0 1 1 2 * OMA.S_mo_488028.dt u v 1 0 2 1 * OMA.S_mo_488028.dt u v 1 3 3 2 * OMA.S_mo_488028.dt u v 3 1 2 3) := by
  have h20 := h 2 0 (by decide)
  have h03 := h 0 3 (by decide)
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h32 := h 3 2 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t5 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 2 0 0 3 * OMA.S_mo_488028.Cr u v 0 1 1 3 * OMA.S_mo_488028.Cr u v 1 2 2 3) * OMA.S_mo_488028.beta u v = -(OMA.S_mo_488028.dt u v 2 0 0 3 * OMA.S_mo_488028.dt u v 0 2 3 0 * OMA.S_mo_488028.dt u v 0 1 1 3 * OMA.S_mo_488028.dt u v 1 0 3 1 * OMA.S_mo_488028.dt u v 1 2 2 3 * OMA.S_mo_488028.dt u v 2 1 3 2) := by
  have h20 := h 2 0 (by decide)
  have h03 := h 0 3 (by decide)
  have h01 := h 0 1 (by decide)
  have h13 := h 1 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h23 := h 2 3 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t6 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 0 1 1 2 * OMA.S_mo_488028.Cr u v 0 2 2 3 * OMA.S_mo_488028.Cr u v 0 3 3 1) * OMA.S_mo_488028.beta u v = -(OMA.S_mo_488028.dt u v 0 1 1 2 * OMA.S_mo_488028.dt u v 1 0 2 1 * OMA.S_mo_488028.dt u v 0 2 2 3 * OMA.S_mo_488028.dt u v 2 0 3 2 * OMA.S_mo_488028.dt u v 0 3 3 1 * OMA.S_mo_488028.dt u v 3 0 1 3) := by
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h02 := h 0 2 (by decide)
  have h23 := h 2 3 (by decide)
  have h03 := h 0 3 (by decide)
  have h31 := h 3 1 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t7 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 0 1 1 3 * OMA.S_mo_488028.Cr u v 0 2 2 1 * OMA.S_mo_488028.Cr u v 0 3 3 2) * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.dt u v 0 1 1 3 * OMA.S_mo_488028.dt u v 1 0 3 1 * OMA.S_mo_488028.dt u v 0 2 2 1 * OMA.S_mo_488028.dt u v 2 0 1 2 * OMA.S_mo_488028.dt u v 0 3 3 2 * OMA.S_mo_488028.dt u v 3 0 2 3) := by
  have h01 := h 0 1 (by decide)
  have h13 := h 1 3 (by decide)
  have h02 := h 0 2 (by decide)
  have h21 := h 2 1 (by decide)
  have h03 := h 0 3 (by decide)
  have h32 := h 3 2 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t8 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 0 1 2 3 * OMA.S_mo_488028.Cr u v 1 2 0 3 * OMA.S_mo_488028.Cr u v 2 0 1 3) * OMA.S_mo_488028.beta u v = -(OMA.S_mo_488028.dt u v 0 1 2 3 * OMA.S_mo_488028.dt u v 1 0 3 2 * OMA.S_mo_488028.dt u v 1 2 0 3 * OMA.S_mo_488028.dt u v 2 1 3 0 * OMA.S_mo_488028.dt u v 2 0 1 3 * OMA.S_mo_488028.dt u v 0 2 3 1) := by
  have h01 := h 0 1 (by decide)
  have h23 := h 2 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h20 := h 2 0 (by decide)
  have h13 := h 1 3 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_t9 (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) :
    (OMA.S_mo_488028.Cr u v 0 1 3 2 * OMA.S_mo_488028.Cr u v 1 2 3 0 * OMA.S_mo_488028.Cr u v 2 0 3 1) * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.dt u v 0 1 3 2 * OMA.S_mo_488028.dt u v 1 0 2 3 * OMA.S_mo_488028.dt u v 1 2 3 0 * OMA.S_mo_488028.dt u v 2 1 0 3 * OMA.S_mo_488028.dt u v 2 0 3 1 * OMA.S_mo_488028.dt u v 0 2 1 3) := by
  have h01 := h 0 1 (by decide)
  have h32 := h 3 2 (by decide)
  have h12 := h 1 2 (by decide)
  have h30 := h 3 0 (by decide)
  have h20 := h 2 0 (by decide)
  have h31 := h 3 1 (by decide)
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  delta OMA.S_mo_488028.Cr OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  field_simp
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_key (u v : Fin 4 → Fin 4 → ℂ) :
    (OMA.S_mo_488028.A u v).det + (OMA.S_mo_488028.At u v).det = - (OMA.S_mo_488028.dt u v 1 0 0 2 * OMA.S_mo_488028.dt u v 0 1 2 0 * OMA.S_mo_488028.dt u v 2 1 1 3 * OMA.S_mo_488028.dt u v 1 2 3 1 * OMA.S_mo_488028.dt u v 0 3 3 2 * OMA.S_mo_488028.dt u v 3 0 2 3) + (OMA.S_mo_488028.dt u v 1 0 0 2 * OMA.S_mo_488028.dt u v 0 1 2 0 * OMA.S_mo_488028.dt u v 1 2 2 3 * OMA.S_mo_488028.dt u v 2 1 3 2 * OMA.S_mo_488028.dt u v 0 3 3 1 * OMA.S_mo_488028.dt u v 3 0 1 3) + (OMA.S_mo_488028.dt u v 1 0 0 3 * OMA.S_mo_488028.dt u v 0 1 3 0 * OMA.S_mo_488028.dt u v 2 1 1 3 * OMA.S_mo_488028.dt u v 1 2 3 1 * OMA.S_mo_488028.dt u v 0 2 2 3 * OMA.S_mo_488028.dt u v 2 0 3 2) - (OMA.S_mo_488028.dt u v 1 0 0 3 * OMA.S_mo_488028.dt u v 0 1 3 0 * OMA.S_mo_488028.dt u v 0 2 2 1 * OMA.S_mo_488028.dt u v 2 0 1 2 * OMA.S_mo_488028.dt u v 1 3 3 2 * OMA.S_mo_488028.dt u v 3 1 2 3) + (OMA.S_mo_488028.dt u v 2 0 0 3 * OMA.S_mo_488028.dt u v 0 2 3 0 * OMA.S_mo_488028.dt u v 0 1 1 2 * OMA.S_mo_488028.dt u v 1 0 2 1 * OMA.S_mo_488028.dt u v 1 3 3 2 * OMA.S_mo_488028.dt u v 3 1 2 3) - (OMA.S_mo_488028.dt u v 2 0 0 3 * OMA.S_mo_488028.dt u v 0 2 3 0 * OMA.S_mo_488028.dt u v 0 1 1 3 * OMA.S_mo_488028.dt u v 1 0 3 1 * OMA.S_mo_488028.dt u v 1 2 2 3 * OMA.S_mo_488028.dt u v 2 1 3 2) - (OMA.S_mo_488028.dt u v 0 1 1 2 * OMA.S_mo_488028.dt u v 1 0 2 1 * OMA.S_mo_488028.dt u v 0 2 2 3 * OMA.S_mo_488028.dt u v 2 0 3 2 * OMA.S_mo_488028.dt u v 0 3 3 1 * OMA.S_mo_488028.dt u v 3 0 1 3) + (OMA.S_mo_488028.dt u v 0 1 1 3 * OMA.S_mo_488028.dt u v 1 0 3 1 * OMA.S_mo_488028.dt u v 0 2 2 1 * OMA.S_mo_488028.dt u v 2 0 1 2 * OMA.S_mo_488028.dt u v 0 3 3 2 * OMA.S_mo_488028.dt u v 3 0 2 3) + (OMA.S_mo_488028.dt u v 0 1 2 3 * OMA.S_mo_488028.dt u v 1 0 3 2 * OMA.S_mo_488028.dt u v 1 2 0 3 * OMA.S_mo_488028.dt u v 2 1 3 0 * OMA.S_mo_488028.dt u v 2 0 1 3 * OMA.S_mo_488028.dt u v 0 2 3 1) - (OMA.S_mo_488028.dt u v 0 1 3 2 * OMA.S_mo_488028.dt u v 1 0 2 3 * OMA.S_mo_488028.dt u v 1 2 3 0 * OMA.S_mo_488028.dt u v 2 1 0 3 * OMA.S_mo_488028.dt u v 2 0 3 1 * OMA.S_mo_488028.dt u v 0 2 1 3) := by
  rw [OMA.S488028_det4, OMA.S488028_det4]
  delta OMA.S_mo_488028.A OMA.S_mo_488028.At
  simp only [Matrix.of_apply, OMA.S488028_pp0, OMA.S488028_pp1, OMA.S488028_pp2, OMA.S488028_pp3, OMA.S488028_pt0, OMA.S488028_pt1, OMA.S488028_pt2, OMA.S488028_pt3]
  simp only [OMA.S488028_c0, OMA.S488028_c1, OMA.S488028_c2, OMA.S488028_c3]
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_bt (u v : Fin 4 → Fin 4 → ℂ) : OMA.S_mo_488028.betat u v = OMA.S_mo_488028.beta u v := by
  delta OMA.S_mo_488028.betat OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  delta OMA.S_mo_488028.dt
  ring

theorem OMA.S488028_bne (u v : Fin 4 → Fin 4 → ℂ) (h : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_488028.dt u v i j j i ≠ 0) : OMA.S_mo_488028.beta u v ≠ 0 := by
  delta OMA.S_mo_488028.beta
  simp only [Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, mul_one, one_mul]
  have g01 := h 0 1 (by decide)
  have g02 := h 0 2 (by decide)
  have g03 := h 0 3 (by decide)
  have g12 := h 1 2 (by decide)
  have g13 := h 1 3 (by decide)
  have g23 := h 2 3 (by decide)
  simp [g01, g02, g03, g12, g13, g23]

theorem OMA.solution : type_of% @OMA.S_mo_488028.main := by
  intro u v h
  have hb := OMA.S488028_bne u v h
  have e1 : OMA.S_mo_488028.D u v * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.A u v).det := div_mul_cancel₀ _ hb
  have e2 : OMA.S_mo_488028.Dt u v * OMA.S_mo_488028.beta u v = (OMA.S_mo_488028.At u v).det := by
    show (OMA.S_mo_488028.At u v).det / OMA.S_mo_488028.betat u v * OMA.S_mo_488028.beta u v = _
    rw [OMA.S488028_bt]
    exact div_mul_cancel₀ _ hb
  apply mul_right_cancel₀ hb
  linear_combination e1 + e2 + OMA.S488028_key u v - OMA.S488028_t0 u v h - OMA.S488028_t1 u v h - OMA.S488028_t2 u v h - OMA.S488028_t3 u v h - OMA.S488028_t4 u v h - OMA.S488028_t5 u v h - OMA.S488028_t6 u v h - OMA.S488028_t7 u v h + OMA.S488028_t8 u v h + OMA.S488028_t9 u v h
