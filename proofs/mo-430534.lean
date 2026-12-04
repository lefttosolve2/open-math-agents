import OMAStatements.S_mo_430534
import Mathlib

/-!
Take `A = B = 1`. Both `(U, S, T, V) = (1, 1, 1, 1)` and `(-1, 1, 1, -1)` are decompositions of
the required form, with objective values `8` and `0`. Whatever the value `f A B` is, one of the
two differs from it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  have hqz1 : OMA.S_mo_430534.IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 1 := by
    unfold OMA.S_mo_430534.IsQZ
    refine ⟨by simp, by simp, fun i j hij => ?_, by simp, by simp⟩
    exact ⟨Matrix.one_apply_ne hij.ne', Matrix.one_apply_ne hij.ne'⟩
  have hqz2 : OMA.S_mo_430534.IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 1 1 (-1) := by
    unfold OMA.S_mo_430534.IsQZ
    refine ⟨by simp, by simp, fun i j hij => ?_, by simp, by simp⟩
    exact ⟨Matrix.one_apply_ne hij.ne', Matrix.one_apply_ne hij.ne'⟩
  have hobj2 : OMA.S_mo_430534.objective (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (-1) = 0 := by
    unfold OMA.S_mo_430534.objective
    have e : ∀ i j : Fin 2, ((-1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) i j) = 0 := by
      intro i j
      rw [Matrix.neg_apply]
      ring
    simp only [e, Finset.sum_const_zero]
  have hobj1 : OMA.S_mo_430534.objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 8 := by
    unfold OMA.S_mo_430534.objective
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    norm_num
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, hqz2, ?_⟩
    rw [hobj2, h]
    norm_num
  · refine ⟨1, 1, 1, 1, hqz1, ?_⟩
    rw [hobj1]
    exact fun h' => h h'.symm
