import OMAStatements.S_mo_201487

/-!
# Block Schur-complement factorization of the six-band voxel matrix

Even/odd reordering with a column-block swap transforms the `2n × 2n` symmetric six-band
matrix `bands n a b` into the `2 × 2` block matrix `fromBlocks D T T Dᵀ`, where `D = pivot n`
is lower unitriangular and `T = evenBands n a b`. Consequently `det D = 1`, `D` is invertible,
and the symmetric LDU factorization gives `det A' = det S` for the Schur complement
`S = Dᵀ - T * D⁻¹ * T`.
-/

namespace OMA.P_mo_201487

open Matrix OMA.S_mo_201487

lemma pivot_lowerTriangular (n : ℕ) (i j : Fin n) (hij : i < j) : pivot n i j = 0 := by
  unfold pivot
  rw [if_neg]
  intro h
  rcases h with h | h <;> omega

lemma pivot_diag (n : ℕ) (i : Fin n) : pivot n i i = 1 := by
  unfold pivot
  rw [if_pos (Or.inl rfl)]

lemma pivot_det_one (n : ℕ) : (pivot n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (pivot n) (fun {i j} hij => pivot_lowerTriangular n i j hij)]
  simp [pivot_diag]

private lemma if_one_zero_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℚ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma submatrix_eq_fromBlocks (n a b : ℕ) :
    (bands n a b).submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i)) =
      Matrix.fromBlocks (pivot n) (evenBands n a b) (evenBands n a b) (pivot n)ᵀ := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp only [Matrix.submatrix_apply, Sum.swap_inl, parityOrder, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, bands, pivot, atOffset]
    refine if_one_zero_eq ?_
    constructor
    · rintro ((h | h) | (h | h) | (h | h)) <;> omega
    · rintro (h | h)
      · left; left; omega
      · left; right; omega
  · simp only [Matrix.submatrix_apply, Sum.swap_inr, parityOrder, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₂, bands, evenBands, atOffset]
    refine if_one_zero_eq ?_
    constructor
    · rintro ((h | h) | (h | h) | (h | h))
      · exfalso; omega
      · exfalso; omega
      · left; left; omega
      · left; right; omega
      · right; left; omega
      · right; right; omega
    · rintro ((h | h) | (h | h))
      · right; left; left; omega
      · right; left; right; omega
      · right; right; left; omega
      · right; right; right; omega
  · simp only [Matrix.submatrix_apply, Sum.swap_inl, parityOrder, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, bands, evenBands, atOffset]
    refine if_one_zero_eq ?_
    constructor
    · rintro ((h | h) | (h | h) | (h | h))
      · exfalso; omega
      · exfalso; omega
      · left; left; omega
      · left; right; omega
      · right; left; omega
      · right; right; omega
    · rintro ((h | h) | (h | h))
      · right; left; left; omega
      · right; left; right; omega
      · right; right; left; omega
      · right; right; right; omega
  · simp only [Matrix.submatrix_apply, Sum.swap_inr, parityOrder, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, bands, pivot, atOffset]
    refine if_one_zero_eq ?_
    constructor
    · rintro ((h | h) | (h | h) | (h | h)) <;> omega
    · rintro (h | h)
      · left; right; omega
      · left; left; omega

lemma schur_ldu (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  dsimp only
  set A := bands n a b
  set T := evenBands n a b
  set D := pivot n
  set S := Dᵀ - T * D⁻¹ * T
  set A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
  have hD_det : D.det = 1 := pivot_det_one n
  have hD_unit : IsUnit D.det := hD_det ▸ isUnit_one
  have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_unit
  have h_mulD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_unit
  have h_fac : A' = fromBlocks 1 0 (T * D⁻¹) 1 *
      fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    have hA' : A' = fromBlocks D T T Dᵀ := submatrix_eq_fromBlocks n a b
    rw [hA']
    congr 1
    · rw [← Matrix.mul_assoc, hD_mul, Matrix.one_mul]
    · rw [Matrix.mul_assoc, h_mulD, Matrix.mul_one]
    · rw [Matrix.mul_assoc T D⁻¹ D, h_mulD, Matrix.mul_one, ← Matrix.mul_assoc T D⁻¹ T]
      dsimp [S]
      abel
  have h_det : A'.det = S.det := by
    rw [h_fac, Matrix.det_mul, Matrix.det_mul]
    rw [Matrix.det_fromBlocks_zero₁₂ (1 : Matrix (Fin n) (Fin n) ℚ) (T * D⁻¹) 1]
    rw [Matrix.det_fromBlocks_zero₁₂ D 0 S]
    rw [Matrix.det_fromBlocks_zero₂₁ (1 : Matrix (Fin n) (Fin n) ℚ) (D⁻¹ * T) 1]
    simp [hD_det]
  exact ⟨hD_det, h_det, h_fac⟩

end OMA.P_mo_201487

open Matrix OMA.P_mo_201487 OMA.S_mo_201487

theorem OMA.solution : type_of% @OMA.S_mo_201487.main :=
  schur_ldu 2621440 256 131072
