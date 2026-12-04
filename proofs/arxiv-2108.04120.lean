import OMAStatements.S_arxiv_2108_04120
import Mathlib

open scoped ComplexOrder

theorem opus41_a2108_e_diag (v : Fin 2 → ℂ) :
    OMA.S_arxiv_2108_04120.e (Matrix.diagonal v) =
      Matrix.diagonal (fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v i)) := by
  unfold OMA.S_arxiv_2108_04120.e
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem opus41_a2108_hpos :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.conjTranspose (!![(1 : ℂ), 1]) * !![(1 : ℂ), 1]).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro H
  set L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1] with hL
  set h : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.conjTranspose (!![(1 : ℂ), 1]) * !![(1 : ℂ), 1] with hh
  have hLH : L.IsHermitian := by
    rw [hL]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    fin_cases i <;> simp
  have hLim : ∀ i j, (L i j).im = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL]
  have hLd : L.IsDiag := Matrix.isDiag_diagonal _
  have hT : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
      OMA.S_arxiv_2108_04120.T : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp
  have heL : OMA.S_arxiv_2108_04120.e L = 1 := by
    rw [hL, opus41_a2108_e_diag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  have hpos : h ∈ OMA.S_arxiv_2108_04120.Pos
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    refine ⟨opus41_a2108_hpos, ?_⟩
    simp
  have key := H 2 1 L hLH hLim hLd (by rw [hT]; exact Matrix.isDiag_one) (by rw [hT, heL]) h hpos
    (1 / 2)
  have e1 : (-((1 / 2 : ℂ) • L)) = Matrix.diagonal ![0, -1 / 2] := by
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : ((1 / 2 : ℂ) • L) = Matrix.diagonal ![0, 1 / 2] := by
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e1, e2, opus41_a2108_e_diag, opus41_a2108_e_diag] at key
  have k01 := congrFun (congrFun key 0) 1
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-1 / 2)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-1 / 2) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hh, Matrix.mul_apply, Fin.sum_univ_two,
    hexp1, hexp2] at k01
  rw [show (2 : ℂ)⁻¹ = 1 / 2 by norm_num, hexp1] at k01
  norm_num at k01
