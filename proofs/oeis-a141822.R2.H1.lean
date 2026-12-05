import OMAReductions.R_oeis_a141822_R2
import Mathlib

-- Credit: @wqty123

namespace OMA.R_oeis_a141822_R2

private def cm (a : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := !![a, 1; 1, 0]

private lemma cm_transpose (a:ℕ) : (cm a).transpose = cm a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma prod_reverse_eq_transpose (l : List ℕ) :
    ((l.reverse.map cm).prod) = ((l.map cm).prod).transpose := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.map_reverse, List.reverse_cons, List.prod_append, Matrix.transpose_mul, cm_transpose]
    have hrev : (List.map cm l).reverse = l.reverse.map cm := by simp
    rw [hrev, ih]

private lemma fold_first_eq_matrix (l : List ℕ) :
    (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
      ((l.map cm).prod) 0 0 := by
  have h : ((l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
      ((l.map cm).prod) 0 0) ∧
    ((l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2 =
      ((l.map cm).prod) 1 0) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, List.map_cons, List.prod_cons]
      rcases ih with ⟨ih1,ih2⟩
      constructor
      · simp [cm, Matrix.mul_apply, Fin.sum_univ_two, ih1, ih2]
      · simp [cm, Matrix.mul_apply, Fin.sum_univ_two, ih1]
  exact h.1

private lemma matrix_fold_key (P : Matrix (Fin 2) (Fin 2) ℕ) (c y : ℕ) :
    (P * (cm (c+1) * cm y * cm 1 * cm c) * P.transpose) 0 0 =
      (y + 1) * ((P * cm (c+1)) 0 0)^2 := by
  simp [cm, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

end OMA.R_oeis_a141822_R2

open OMA.R_oeis_a141822_R2 in
theorem OMA.solution : OMA.R_oeis_a141822_R2.H1 := by
  intro u c y
  rw [fold_first_eq_matrix, fold_first_eq_matrix]
  rw [show ((u ++ [c + 1, y, 1, c] ++ u.reverse).map cm).prod =
      (u.map cm).prod * ((cm (c + 1) * cm y * cm 1 * cm c) * (u.reverse.map cm).prod) by
    simp [List.map_append, List.prod_append, mul_assoc]
  ]
  rw [prod_reverse_eq_transpose]
  rw [show ((u ++ [c + 1]).map cm).prod = (u.map cm).prod * cm (c + 1) by
    simp [List.map_append, List.prod_append]
  ]
  rw [← mul_assoc]
  exact matrix_fold_key ((u.map cm).prod) c y
