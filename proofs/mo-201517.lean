import OMAStatements.S_mo_201517
import Mathlib

namespace OMA.P_mo_201517

open OMA.S_mo_201517

theorem solution :
    ∀ (K : Type) [Field K] [CharZero K] (f : ℕ → K) (t : K) (s : ℕ → K), s 0 = 1 →
      (∀ n, 0 < n → s n = (1 / n) * ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) * f k * s (n - k)) →
        s 4 = Matrix.det !![f 1 / 4, f 2 / 4, f 3 / 4, f 4 / 4;
          -t, f 1 / 3, f 2 / 3, f 3 / 3;
          0, -t, f 1 / 2, f 2 / 2;
          0, 0, -t, f 1] := by
  intro K _ _ f t s hs0 hrec
  have hs1 : s 1 = f 1 := by
    have h := hrec 1 (by decide)
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at h
    simp [hs0] at h
    exact h
  have hs2 : s 2 = (1 / 2 : K) * (f 1 * s 1 + t * f 2) := by
    have h := hrec 2 (by decide)
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at h
    simp [hs0] at h
    rw [one_div]
    exact h
  have hs3 : s 3 = (1 / 3 : K) * (f 1 * s 2 + t * f 2 * s 1 + t ^ 2 * f 3) := by
    have h := hrec 3 (by decide)
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
    simp [hs0] at h
    rw [one_div]
    linear_combination h
  have hs4 : s 4 = (1 / 4 : K) * (f 1 * s 3 + t * f 2 * s 2 + t ^ 2 * f 3 * s 1 + t ^ 3 * f 4) := by
    have h := hrec 4 (by decide)
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h
    simp [hs0] at h
    rw [one_div]
    linear_combination h
  rw [hs4, hs3, hs2, hs1, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue]
  norm_num
  ring

end OMA.P_mo_201517

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := OMA.P_mo_201517.solution
