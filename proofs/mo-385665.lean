import OMAStatements.S_mo_385665
import Mathlib

namespace OMA.P385665

open OMA.S_mo_385665 Polynomial

theorem energy_eq (A : Matrix (Fin 4) (Fin 4) ℝ) (s : Multiset ℝ)
    (h : A.charpoly = (s.map fun r => X - C r).prod) :
    energy A = (s.map (fun x => |x|)).sum := by
  unfold energy
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

theorem pair (a b s p : ℝ) (hs : a + b = s) (hp : a * b = p) :
    (X - C a) * (X - C b) = X ^ 2 - C s * X + C p := by
  rw [← hs, ← hp, map_add, map_mul]
  ring

theorem cp0 : G0.charpoly = X ^ 4 - 6 * X ^ 2 - 8 * X - 3 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G0, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem cp1 : G1.charpoly = X ^ 4 - 5 * X ^ 2 - 4 * X := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G1, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem cp2 : G2.charpoly = X ^ 4 - 4 * X ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G2, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem cp3 : G3.charpoly = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G3, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem cp4 : G4.charpoly = X ^ 4 - 2 * X ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G4, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem cp5 : G5.charpoly = X ^ 4 - X ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, G5, Matrix.submatrix,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem e0 : energy G0 = 6 := by
  rw [energy_eq G0 {3, -1, -1, -1}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [cp0]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    simp [Polynomial.C_ofNat]
    ring

theorem e1 : energy G1 = 1 + Real.sqrt 17 := by
  have h17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [energy_eq G1 {0, -1, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 17) / 2),
      abs_of_neg (by linarith : (1 - Real.sqrt 17) / 2 < 0)]
    norm_num
    ring
  · rw [cp1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [pair _ _ 1 (-4) (by ring) (by linear_combination (-1 / 4 : ℝ) * h17)]
    simp [Polynomial.C_ofNat]
    ring

theorem e2 : energy G2 = 4 := by
  rw [energy_eq G2 {0, 0, 2, -2}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [cp2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    simp [Polynomial.C_ofNat]
    ring

theorem e3 : energy G3 = 2 * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [energy_eq G3 {(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2, (-1 + Real.sqrt 5) / 2,
    (-1 - Real.sqrt 5) / 2}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2),
      abs_of_neg (by linarith : (1 - Real.sqrt 5) / 2 < 0),
      abs_of_pos (by linarith : (0 : ℝ) < (-1 + Real.sqrt 5) / 2),
      abs_of_neg (by linarith : (-1 - Real.sqrt 5) / 2 < 0)]
    ring
  · rw [cp3]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [pair _ _ (-1) (-1) (by ring) (by linear_combination (-1 / 4 : ℝ) * h5), ← mul_assoc,
      pair _ _ 1 (-1) (by ring) (by linear_combination (-1 / 4 : ℝ) * h5)]
    simp [Polynomial.C_ofNat]
    ring

theorem e4 : energy G4 = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [energy_eq G4 {0, 0, Real.sqrt 2, -Real.sqrt 2}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos hpos, abs_of_neg (by linarith : -Real.sqrt 2 < 0)]
    norm_num
    ring
  · rw [cp4]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [pair _ _ 0 (-2) (by ring) (by linear_combination (-1 : ℝ) * h2)]
    simp [Polynomial.C_ofNat]
    ring

theorem e5 : energy G5 = 2 := by
  rw [energy_eq G5 {0, 0, 1, -1}]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [cp5]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    simp [Polynomial.C_ofNat]
    ring

end OMA.P385665

theorem OMA.solution : type_of% @OMA.S_mo_385665.main := by
  exact ⟨OMA.P385665.e0, OMA.P385665.e1, OMA.P385665.e2, OMA.P385665.e3, OMA.P385665.e4,
    OMA.P385665.e5⟩
