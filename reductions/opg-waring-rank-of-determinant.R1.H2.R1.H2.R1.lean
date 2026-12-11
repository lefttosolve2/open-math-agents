import OMAReductions.R_opg_waring_rank_of_determinant_R1_H2_R1

/-!
Determinant-one changes of rows and columns reduce the first coefficient
matrix of a cubic Waring decomposition to diagonal form. The remaining
cases distinguish invertible and singular diagonal matrices.
-/
-- Credit: @para1lel

namespace OMA.R_opg_waring_rank_of_determinant_R1_H2_R1_H2_R1

open OMA.S_opg_waring_rank_of_determinant
open scoped Matrix

private theorem eval_det (x : Entry → ℂ) :
    MvPolynomial.eval x genericDeterminant = (Matrix.of fun i j => x (i, j)).det := by
  change (MvPolynomial.eval x) (Matrix.of fun (i j : Fin 3) =>
    (MvPolynomial.X (i, j) : MvPolynomial Entry ℂ)).det = _
  rw [(MvPolynomial.eval x).map_det]
  congr 1
  ext i j
  simp

private theorem eval_form (c x : Entry → ℂ) :
    MvPolynomial.eval x (linearForm c) =
      Matrix.trace ((Matrix.of fun i j => c (i, j))ᵀ * Matrix.of fun i j => x (i, j)) := by
  simp only [linearForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  exact Finset.sum_comm

private theorem normalized_decomposition (coeff : Fin 17 → Entry → ℂ)
    (nonzero : ∀ k, coeff k ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∀ c : ℂ, coeff j ≠ fun e => c * coeff i e)
    (decomp : genericDeterminant = ∑ k, linearForm (coeff k) ^ 3) :
    ∃ normalized : Fin 17 → Entry → ℂ,
      (∀ k, normalized k ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, normalized j ≠ fun e => c * normalized i e) ∧
      (∀ i j, i ≠ j → normalized 0 (i, j) = 0) ∧
      genericDeterminant = ∑ k, linearForm (normalized k) ^ 3 := by
  classical
  obtain ⟨L, R, d, diagonal⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal
    (Matrix.of fun i j => coeff 0 (i, j))
  let A := (L.map Matrix.TransvectionStruct.toMatrix).prod
  let B := (R.map Matrix.TransvectionStruct.toMatrix).prod
  have hA : A.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L
  have hB : B.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod R
  let F (c : Entry → ℂ) (e : Entry) :=
    (A * (Matrix.of fun i j => c (i, j)) * B) e.1 e.2
  have injective : Function.Injective F := by
    intro c d h
    have heq : A * (Matrix.of fun i j => c (i, j)) * B =
        A * (Matrix.of fun i j => d (i, j)) * B := by
      ext i j
      exact congrFun h (i, j)
    have hAu : IsUnit A.det := by rw [hA]; exact isUnit_one
    have hBu : IsUnit B.det := by rw [hB]; exact isUnit_one
    have cancel := congrArg (fun M => A⁻¹ * M * B⁻¹) heq
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hBu] at cancel
    funext e
    exact congrFun (congrFun cancel e.1) e.2
  have F_zero : F 0 = 0 := by
    funext e
    change (A * (0 : Matrix (Fin 3) (Fin 3) ℂ) * B) e.1 e.2 = 0
    simp
  have F_smul (a : ℂ) (c : Entry → ℂ) : F (fun e => a * c e) = fun e => a * F c e := by
    funext e
    let C : Matrix (Fin 3) (Fin 3) ℂ := fun i j => c (i, j)
    change (A * (a • C) * B) e.1 e.2 = (a • (A * C * B)) e.1 e.2
    rw [Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨F ∘ coeff, ?_, ?_, ?_, ?_⟩
  · intro k h
    exact nonzero k (injective (h.trans F_zero.symm))
  · intro i j hij a h
    exact distinct i j hij a (injective (h.trans (F_smul a (coeff i)).symm))
  · intro i j hij
    change (A * (Matrix.of fun i j => coeff 0 (i, j)) * B) i j = 0
    rw [diagonal, Matrix.diagonal_apply_ne d hij]
  · apply MvPolynomial.funext
    intro x
    let X : Matrix (Fin 3) (Fin 3) ℂ := fun i j => x (i, j)
    let y : Entry → ℂ := fun e => (Aᵀ * X * Bᵀ) e.1 e.2
    have hdet : MvPolynomial.eval y genericDeterminant = MvPolynomial.eval x genericDeterminant := by
      rw [eval_det, eval_det]
      change (Aᵀ * X * Bᵀ).det = X.det
      simp [Matrix.det_mul, hA, hB]
    have hform (c : Entry → ℂ) :
        MvPolynomial.eval x (linearForm (F c)) = MvPolynomial.eval y (linearForm c) := by
      rw [eval_form, eval_form]
      let C : Matrix (Fin 3) (Fin 3) ℂ := fun i j => c (i, j)
      change Matrix.trace ((A * C * B)ᵀ * X) = Matrix.trace (Cᵀ * (Aᵀ * X * Bᵀ))
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc
        _ = Matrix.trace (Bᵀ * (Cᵀ * (Aᵀ * X))) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Bᵀ (Cᵀ * (Aᵀ * X))
    rw [← hdet, decomp]
    simp only [map_sum, map_pow, Function.comp_apply, hform]

/-- Exclude normalized decompositions whose first coefficient is invertible diagonal. -/
def H1 : Prop :=
  ∀ coeff : Fin 17 → Entry → ℂ,
    (∀ k, coeff k ≠ 0) →
    (∀ i j, i ≠ j → ∀ c : ℂ, coeff j ≠ fun e => c * coeff i e) →
    (∀ i j, i ≠ j → coeff 0 (i, j) = 0) → (∀ i, coeff 0 (i, i) ≠ 0) →
    genericDeterminant ≠ ∑ k, linearForm (coeff k) ^ 3

/-- Exclude normalized decompositions whose first coefficient is singular diagonal. -/
def H2 : Prop :=
  ∀ coeff : Fin 17 → Entry → ℂ,
    (∀ k, coeff k ≠ 0) →
    (∀ i j, i ≠ j → ∀ c : ℂ, coeff j ≠ fun e => c * coeff i e) →
    (∀ i j, i ≠ j → coeff 0 (i, j) = 0) → (∃ i, coeff 0 (i, i) = 0) →
    genericDeterminant ≠ ∑ k, linearForm (coeff k) ^ 3

theorem main : H1 → H2 → OMA.R_opg_waring_rank_of_determinant_R1_H2_R1.H2 := by
  classical
  rintro hInvertible hSingular ⟨coeff, hzero, hdistinct, heq⟩
  obtain ⟨normalized, hnonzero, hprojective, hdiagonal, hnormalized⟩ :=
    normalized_decomposition coeff hzero hdistinct heq
  by_cases h : ∃ i, normalized 0 (i, i) = 0
  · exact hSingular normalized hnonzero hprojective hdiagonal h hnormalized
  · exact hInvertible normalized hnonzero hprojective hdiagonal (fun i hi => h ⟨i, hi⟩) hnormalized

end OMA.R_opg_waring_rank_of_determinant_R1_H2_R1_H2_R1
