import OMAStatements.S_mo_98704

open OMA.S_mo_98704

open Matrix
open scoped Kronecker

private theorem averaged_diagonal (a : Fin 2 → ℂ) :
    averaged (diagonal a) =
      diagonal (fun i : Fin 2 × Fin 2 =>
        (2 : ℂ)⁻¹ * (a i.1 * star (a i.2) + star (a i.1) * a i.2)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [averaged, Matrix.kronecker_apply, Matrix.diagonal_apply, hi, hj, Prod.ext_iff]

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let a : Fin 2 → ℂ := ![1, Complex.I]
  let U := Matrix.diagonal a
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [show U = Matrix.diagonal a from rfl, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [a, Complex.I_mul_I]
  · rw [show U = Matrix.diagonal a from rfl, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [a, Complex.I_mul_I]
  · intro h
    change averaged (diagonal a * diagonal a) = averaged (diagonal a) * averaged (diagonal a) at h
    rw [Matrix.diagonal_mul_diagonal, averaged_diagonal, averaged_diagonal,
      Matrix.diagonal_mul_diagonal] at h
    have he := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0,1) (0,1)) h
    norm_num [a, Matrix.diagonal_apply, Complex.I_mul_I] at he
