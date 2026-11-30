import OMAStatements.S_arxiv_2108_04120
import Mathlib

open OMA.S_arxiv_2108_04120

open scoped ComplexOrder

namespace OMA.P_arxiv_2108_04120

/-- `e(diag(0, c)) = diag(1, exp(2πi c))`. -/
lemma e_diag (c : ℂ) :
    e (Matrix.diagonal ![0, c]) =
      Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * c)] := by
  unfold e
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

end OMA.P_arxiv_2108_04120

/-- Counterexample: the trivial representation of dimension 2, the exponent matrix
`L = diag(0, 1)` (real, Hermitian, diagonal, with `e(L) = I = ρ(T)`), the positive definite
matrix `h = [[2, 1], [1, 2]]` and `z = 1/2`: then `e(∓L/2) = diag(1, −1)` and
`e(−L/2) h e(L/2) = [[2, −1], [−1, 2]] ≠ h`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro H
  set L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1] with hL
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0] with hB
  set h : Matrix (Fin 2) (Fin 2) ℂ := 1 + Matrix.conjTranspose B * B with hh
  have hpos : h.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)
  have h1 : e L = 1 := by
    rw [hL, OMA.P_arxiv_2108_04120.e_diag]
    have : Complex.exp (2 * Real.pi * Complex.I * 1) = 1 := by
      rw [mul_one]; exact Complex.exp_two_pi_mul_I
    rw [this]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have key := H 2 1 L ?_ ?_ ?_ ?_ ?_ h ⟨hpos, by simp⟩ (1/2)
  · have hm : e (-((1/2 : ℂ) • L)) = Matrix.diagonal ![1, -1] := by
      rw [hL, ← Matrix.diagonal_smul, Matrix.diagonal_neg]
      have : (fun i => -((1/2 : ℂ) • ![(0:ℂ), 1]) i) = ![0, -(1/2)] := by
        ext i; fin_cases i <;> simp
      rw [this, OMA.P_arxiv_2108_04120.e_diag]
      congr 1
      have : Complex.exp (2 * Real.pi * Complex.I * (-(1/2))) = -1 := by
        have : (2 * Real.pi * Complex.I * (-(1/2)) : ℂ) = -(Real.pi * Complex.I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [this]
    have hp : e ((1/2 : ℂ) • L) = Matrix.diagonal ![1, -1] := by
      rw [hL, ← Matrix.diagonal_smul]
      have : ((1/2 : ℂ) • ![(0:ℂ), 1]) = ![0, 1/2] := by
        ext i; fin_cases i <;> simp
      rw [this, OMA.P_arxiv_2108_04120.e_diag]
      congr 1
      have : Complex.exp (2 * Real.pi * Complex.I * (1/2)) = -1 := by
        have : (2 * Real.pi * Complex.I * (1/2) : ℂ) = (Real.pi * Complex.I) := by ring
        rw [this, Complex.exp_pi_mul_I]
      rw [this]
    rw [hm, hp] at key
    have := congrFun (congrFun key 0) 1
    simp [hh, hB, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · rw [hL]
    exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)
  · intro i j; rw [hL]; fin_cases i <;> fin_cases j <;> simp
  · exact Matrix.isDiag_diagonal _
  · simp
  · simp [h1]
