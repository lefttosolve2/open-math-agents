import OMAStatements.S_mo_201487

-- MathOverflow 201487 by user69820; Lean statement by unbowedgod.
-- Uses mathlib’s Schur-complement and triangular determinant theorems.
open Matrix OMA.S_mo_201487

private theorem general (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  dsimp only
  have hd : (pivot n).det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [pivot]
    · intro i j hij
      change i.val < j.val at hij
      simp [pivot, show ¬ (i.val = j.val ∨ i.val = j.val + 1) by omega]
  let _ := invertibleOfIsUnitDet (pivot n) (hd ▸ isUnit_one)
  have hb : (bands n a b).submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i)) =
      fromBlocks (pivot n) (evenBands n a b) (evenBands n a b) (pivot n)ᵀ := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (if ((2 * i.val) + 1 = (2 * j.val + 1) ∨ (2 * j.val + 1) + 1 = (2 * i.val)) ∨ ((2 * i.val) + (2 * a) = (2 * j.val + 1) ∨ (2 * j.val + 1) + (2 * a) = (2 * i.val)) ∨ ((2 * i.val) + (2 * b) = (2 * j.val + 1) ∨ (2 * j.val + 1) + (2 * b) = (2 * i.val)) then (1 : ℚ) else 0) = (if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0)
        congr 1; apply propext; omega
      | inr j =>
        change (if ((2 * i.val) + 1 = (2 * j.val) ∨ (2 * j.val) + 1 = (2 * i.val)) ∨ ((2 * i.val) + (2 * a) = (2 * j.val) ∨ (2 * j.val) + (2 * a) = (2 * i.val)) ∨ ((2 * i.val) + (2 * b) = (2 * j.val) ∨ (2 * j.val) + (2 * b) = (2 * i.val)) then (1 : ℚ) else 0) = (if (i.val + a = j.val ∨ j.val + a = i.val) ∨ (i.val + b = j.val ∨ j.val + b = i.val) then 1 else 0)
        congr 1; apply propext; omega
    | inr i =>
      cases j with
      | inl j =>
        change (if ((2 * i.val + 1) + 1 = (2 * j.val + 1) ∨ (2 * j.val + 1) + 1 = (2 * i.val + 1)) ∨ ((2 * i.val + 1) + (2 * a) = (2 * j.val + 1) ∨ (2 * j.val + 1) + (2 * a) = (2 * i.val + 1)) ∨ ((2 * i.val + 1) + (2 * b) = (2 * j.val + 1) ∨ (2 * j.val + 1) + (2 * b) = (2 * i.val + 1)) then (1 : ℚ) else 0) = (if (i.val + a = j.val ∨ j.val + a = i.val) ∨ (i.val + b = j.val ∨ j.val + b = i.val) then 1 else 0)
        congr 1; apply propext; omega
      | inr j =>
        change (if ((2 * i.val + 1) + 1 = (2 * j.val) ∨ (2 * j.val) + 1 = (2 * i.val + 1)) ∨ ((2 * i.val + 1) + (2 * a) = (2 * j.val) ∨ (2 * j.val) + (2 * a) = (2 * i.val + 1)) ∨ ((2 * i.val + 1) + (2 * b) = (2 * j.val) ∨ (2 * j.val) + (2 * b) = (2 * i.val + 1)) then (1 : ℚ) else 0) = (if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0)
        congr 1; apply propext; omega
  rw [hb]
  exact ⟨hd, by rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, hd, one_mul], by
    simpa only [invOf_eq_nonsing_inv] using fromBlocks_eq_of_invertible₁₁ (pivot n)
      (evenBands n a b) (evenBands n a b) (pivot n)ᵀ⟩

theorem OMA.solution : type_of% @OMA.S_mo_201487.main := general 2621440 256 131072
