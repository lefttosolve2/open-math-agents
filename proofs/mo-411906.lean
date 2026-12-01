import OMAStatements.S_mo_411906
import Mathlib

/-!
`A = [[1, 0, 0], [0, i, 0]]` lies in `proposed` (`|1|² + i² = 0`) but not in `cone`: a scalar
multiple of a rank-one matrix has rank at most one, while the `2 × 2` minor of `A` on the first
two columns is `i ≠ 0`, so `A` has rank two.
-/

open OMA.S_mo_411906

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  let A : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, Complex.I, 0]
  have hA : A ∈ proposed := by
    simp [proposed, A]
  rw [h] at hA
  obtain ⟨B, z, hB, hAB⟩ := hA
  have h1 : A.rank ≤ 1 := by
    rw [hAB, Matrix.smul_eq_diagonal_mul]
    exact (Matrix.rank_mul_le_right _ _).trans hB.le
  have h2 : (A.submatrix id (fun j : Fin 2 => Fin.castLE (by norm_num) j)).rank = 2 := by
    have hdet : (A.submatrix id (fun j : Fin 2 => Fin.castLE (by norm_num) j)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [A]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have h3 := Matrix.rank_submatrix_le A id (fun j : Fin 2 => Fin.castLE (by norm_num) j)
  omega
