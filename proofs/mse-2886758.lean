import OMAStatements.S_mse_2886758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2886758.main := by
  intro u v w h hli
  have h1 : dotProduct w (crossProduct u v) = 0 := by
    have := congrArg (fun z => dotProduct w z) h
    simp only [dotProduct_add, dotProduct_zero] at this
    rw [dot_cross_self, dot_self_cross, add_zero, add_zero] at this
    exact this
  have hdet : Matrix.det ![u, v, w] = 0 := by
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    exact h1
  have hu := (Matrix.linearIndependent_rows_iff_isUnit (A := (![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ))).mp hli
  have hu2 : IsUnit (Matrix.det (![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ)) := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hd0 : Matrix.det (![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ) = 0 := hdet
  rw [hd0] at hu2
  exact not_isUnit_zero hu2
