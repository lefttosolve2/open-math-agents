import OMAStatements.S_mo_201487
import Mathlib

open Matrix OMA.S_mo_201487 in
theorem OMA.po_inl (n : ℕ) (i : Fin n) : (parityOrder n (Sum.inl i)).val = 2 * i.val := rfl

open Matrix OMA.S_mo_201487 in
theorem OMA.po_inr (n : ℕ) (i : Fin n) : (parityOrder n (Sum.inr i)).val = 2 * i.val + 1 := rfl

open Matrix OMA.S_mo_201487 in
theorem OMA.pivot_det (n : ℕ) : (pivot n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [pivot]
  · intro i j hij
    have h : i < j := hij
    have h2 := Fin.lt_def.mp h
    unfold pivot
    rw [if_neg]
    omega

open Matrix OMA.S_mo_201487 in
theorem OMA.block_form (n a b : ℕ) :
    (bands n a b).submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i)) =
      fromBlocks (pivot n) (evenBands n a b) (evenBands n a b) (pivot n)ᵀ := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, fromBlocks_apply₁₁, Sum.swap_inl, bands, pivot, atOffset]
    refine if_congr ?_ rfl rfl
    rw [OMA.po_inl, OMA.po_inr]
    omega
  · simp only [submatrix_apply, fromBlocks_apply₁₂, Sum.swap_inr, bands, evenBands, atOffset]
    refine if_congr ?_ rfl rfl
    rw [OMA.po_inl, OMA.po_inl]
    omega
  · simp only [submatrix_apply, fromBlocks_apply₂₁, Sum.swap_inl, bands, evenBands, atOffset]
    refine if_congr ?_ rfl rfl
    rw [OMA.po_inr, OMA.po_inr]
    omega
  · simp only [submatrix_apply, fromBlocks_apply₂₂, Sum.swap_inr, bands, pivot, atOffset,
      transpose_apply]
    refine if_congr ?_ rfl rfl
    rw [OMA.po_inr, OMA.po_inl]
    omega

open Matrix OMA.S_mo_201487 in
theorem OMA.aux_general (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  intro A T D S A'
  have hD : D.det = 1 := OMA.pivot_det n
  have hU : IsUnit D.det := by rw [hD]; exact isUnit_one
  have hfac : A' = fromBlocks 1 0 (T * D⁻¹) 1 *
      fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    have hA : A' = fromBlocks D T T Dᵀ := OMA.block_form n a b
    rw [hA, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hU, Matrix.nonsing_inv_mul_cancel_right _ _ hU]
    congr 1
    show Dᵀ = T * (D⁻¹ * T) + (Dᵀ - T * D⁻¹ * T)
    rw [Matrix.mul_assoc]
    abel
  refine ⟨hD, ?_, hfac⟩
  rw [hfac]
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, hD, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_201487.main := by
  intro n A T D S A'
  exact OMA.aux_general 2621440 256 131072
