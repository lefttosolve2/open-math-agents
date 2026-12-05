import OMAStatements.S_mo_208366

open Matrix Polynomial LaurentPolynomial OMA.S_mo_208366
open scoped MatrixGroups

private def shear {R : Type*} [CommRing R] (r : R) : SL(2, R) :=
  ⟨!![1, r; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private lemma map_shear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    SpecialLinearGroup.map f (shear r) = shear (f r) := by
  ext i j
  change f (shear r i j) = shear (f r) i j
  fin_cases i <;> fin_cases j <;> simp [shear]

private lemma inv_shear {R : Type*} [CommRing R] (r : R) : (shear r)⁻¹ = shear (-r) := by
  apply Subtype.ext
  change (Matrix.adjugate !![1, r; 0, 1]) = _
  simp [Matrix.adjugate_fin_two_of, shear]

private lemma transpose_inv {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹).transpose = (A.transpose)⁻¹ := by
  apply Subtype.ext
  exact Matrix.adjugate_transpose A.1

private lemma map_transpose {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : SL(2, R)) :
    SpecialLinearGroup.map f A.transpose = (SpecialLinearGroup.map f A).transpose := by
  rfl

private lemma evalA_pos (u : (LaurentSeries ℂ)ˣ) (n : ℕ) :
    evalA u (shear (LaurentPolynomial.T (n : ℤ))) =
      evalP u (shear (X ^ n)) := by
  simp [evalA, evalP, map_shear]

private lemma evalA_neg (u : (LaurentSeries ℂ)ˣ) (n : ℕ) :
    evalA u (shear (LaurentPolynomial.T (-(n : ℤ)))) =
      evalP u⁻¹ (shear (X ^ n)) := by
  simp [evalA, evalP, map_shear]

private lemma evalP_flip (u : (LaurentSeries ℂ)ˣ) (n : ℕ) :
    evalP u (shear ((-X) ^ n)) = evalP (-u) (shear (X ^ n)) := by
  unfold evalP
  rw [map_shear, map_shear, map_pow, map_pow, map_neg]
  simp

private lemma invUnit_neg (u : (LaurentSeries ℂ)ˣ) : (-u)⁻¹ = -(u⁻¹) := by
  apply Units.ext
  simp [Units.val_neg]

private lemma shearMulTranspose01 {R : Type*} [CommRing R] (r s : R) :
    (shear r * (shear s).transpose) 0 1 = r := by
  change (!![1, r; 0, 1] * (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) R)ᵀ) 0 1 = r
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma transposeMulShear01 {R : Type*} [CommRing R] (r s : R) :
    ((shear r).transpose * shear s) 0 1 = s := by
  change ((!![1, r; 0, 1] : Matrix (Fin 2) (Fin 2) R)ᵀ * !![1, s; 0, 1]) 0 1 = s
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma oneTranspose {R : Type*} [CommRing R] : (1 : SL(2, R)).transpose = 1 := by
  apply Subtype.ext
  exact Matrix.transpose_one

private lemma shear_mul_inv (r : LaurentSeries ℂ) : shear r * shear (-r) = 1 := by
  rw [← inv_shear, mul_inv_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_208366.main := by
  constructor
  · let B : SL(2, Polynomial ℂ) := shear 1
    let C : SL(2, Polynomial ℂ) := shear (-1)
    have hB (u : (LaurentSeries ℂ)ˣ) : evalP u B = shear 1 := by
      simp [B, evalP, map_shear]
    have hC (u : (LaurentSeries ℂ)ˣ) : evalP u C = shear (-1) := by
      simp [C, evalP, map_shear]
    refine ⟨1, B, C, ?_, ?_, ?_⟩
    · unfold compatible
      rw [hB, hC, map_one, map_one, inv_one]
      rw [oneTranspose, mul_one, shear_mul_inv]
    · rw [hB, hB, inv_shear]
      intro h
      have he := congrArg (fun A : SL(2, LaurentSeries ℂ) => A 0 1) h
      rw [shearMulTranspose01] at he
      simp at he
    · rw [hC, hC, inv_shear]
      intro h
      have he := congrArg (fun A : SL(2, LaurentSeries ℂ) => A 0 1) h
      rw [transposeMulShear01] at he
      simp at he
  · constructor
    · intro n
      constructor
      · let A : SL(2, LaurentPolynomial ℂ) := shear (LaurentPolynomial.T (-(n : ℤ)))
        let B : SL(2, Polynomial ℂ) := shear (X ^ n) * (shear ((-X) ^ n)).transpose
        refine ⟨A, B, ?_, ?_, ?_⟩
        · unfold compatible
          dsimp [A, B]
          rw [evalA_neg, evalA_neg, invUnit_neg, ← evalP_flip, map_one, mul_one,
            map_mul, transpose_inv]
          change _ = (evalP t⁻¹ (shear (X ^ n)) *
            (evalP t⁻¹ (shear ((-X) ^ n))).transpose) *
            (evalP t⁻¹ (shear ((-X) ^ n))).transpose⁻¹
          group
        · dsimp only [B]
          rw [shearMulTranspose01, Polynomial.natDegree_X_pow]
        · dsimp [A]
          rw [evalA_neg]
          have h : evalP t⁻¹ (shear (X ^ n)) =
              shear ((↑(t⁻¹) : LaurentSeries ℂ) ^ n) := by simp [evalP, map_shear]
          rw [h]
          change (Matrix.adjugate !![1, (↑(t⁻¹) : LaurentSeries ℂ) ^ n; 0, 1]) 0 1 = _
          rw [Matrix.adjugate_fin_two_of]
          rfl
      · let A : SL(2, LaurentPolynomial ℂ) := shear (LaurentPolynomial.T (n : ℤ))
        let C : SL(2, Polynomial ℂ) := (shear ((-X) ^ n)).transpose * shear (X ^ n)
        refine ⟨A, C, ?_, ?_⟩
        · unfold compatible
          dsimp [A, C]
          rw [evalA_pos, evalA_pos, ← evalP_flip, map_one, one_mul, map_mul, transpose_inv]
          change _ = (evalP t (shear ((-X) ^ n))).transpose⁻¹ *
            ((evalP t (shear ((-X) ^ n))).transpose * evalP t (shear (X ^ n)))
          group
        · dsimp only [C]
          rw [transposeMulShear01, Polynomial.natDegree_X_pow]
    · let A : SL(2, LaurentPolynomial ℂ) :=
        ⟨!![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)], by
          rw [Matrix.det_fin_two_of, zero_mul, sub_zero, ← LaurentPolynomial.T_add]
          norm_num⟩
      let B : SL(2, Polynomial ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩
      let C : SL(2, Polynomial ℂ) := B
      have htinv : (↑t⁻¹ : LaurentSeries ℂ) = HahnSeries.single (-1) 1 := by
        apply mul_left_cancel₀ t.ne_zero
        have hu : (↑t : LaurentSeries ℂ) * ↑t⁻¹ = 1 := by simp
        rw [hu]
        change 1 = HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1
        rw [HahnSeries.single_mul_single]
        simp
      have hmat (u : (LaurentSeries ℂ)ˣ) :
          (evalA u A).1 = !![(u : LaurentSeries ℂ), 0; 0, (↑u⁻¹ : LaurentSeries ℂ)] := by
        ext1 i j
        change LaurentPolynomial.eval₂ HahnSeries.C u (A i j) = _
        fin_cases i <;> fin_cases j <;> simp [A]
      have hconst (u : (LaurentSeries ℂ)ˣ) :
          (evalP u B).1 = !![0, 1; -1, 0] := by
        ext1 i j
        change Polynomial.eval₂ HahnSeries.C (u : LaurentSeries ℂ) (B i j) = _
        fin_cases i <;> fin_cases j <;> simp [B]
      refine ⟨A, B, C, ?_, ?_⟩
      · apply Subtype.ext
        change (evalA t A).1 = (evalP t⁻¹ B).1 *
          ((evalA (-t) A).1.adjugate)ᵀ * (evalP t C).1
        rw [hmat, hmat, hconst, show C = B by rfl, hconst, Matrix.adjugate_fin_two_of,
          invUnit_neg]
        ext1 i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_neg, neg_mul]
          <;> ring
      · intro k
        change (Matrix.of fun i j => ((evalA t A).1.adjugate i j).coeff k).det = 0
        rw [hmat, Matrix.adjugate_fin_two_of, Matrix.det_fin_two]
        change ((↑t⁻¹ : LaurentSeries ℂ).coeff k) *
          ((↑t : LaurentSeries ℂ).coeff k) - ((-(0 : LaurentSeries ℂ)).coeff k) *
            ((-(0 : LaurentSeries ℂ)).coeff k) = 0
        rw [htinv]
        change (HahnSeries.single (-1 : ℤ) (1 : ℂ)).coeff k *
          (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff k - _ = 0
        by_cases hk : k = -1
        · subst k
          norm_num [HahnSeries.coeff_single]
        · simp [hk, HahnSeries.coeff_single]
