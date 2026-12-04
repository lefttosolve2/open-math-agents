import OMAStatements.S_arxiv_2205_03760

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ
  let Q := S * Sᵀ
  let A := Sᵀ * S + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let B := Q + γ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hpos {k : ℕ} : (γ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have hA : A.PosDef := hpos.posSemidef_add (by simpa using posSemidef_conjTranspose_mul_self S)
  have hB : B.PosDef := hpos.posSemidef_add (by simpa [Q] using posSemidef_self_mul_conjTranspose S)
  have iuA := hA.isUnit
  have iuB := hB.isUnit
  have invA : A⁻¹ * A = 1 := nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp iuA)
  have invB : B * B⁻¹ = 1 := mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp iuB)
  have hS : A * Sᵀ = Sᵀ * B := by
    dsimp [A, B, Q]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hI : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc
      _ = (A⁻¹ * A) * (Sᵀ * B⁻¹) := by rw [invA, Matrix.one_mul]
      _ = (A⁻¹ * (A * Sᵀ)) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * Sᵀ) * (B * B⁻¹) := by simp only [hS, Matrix.mul_assoc]
      _ = _ := by rw [invB, Matrix.mul_one]
  refine ⟨⟨mulVec_injective_iff_isUnit.mpr iuA, mulVec_surjective_iff_isUnit.mpr iuA⟩,
    ⟨mulVec_injective_iff_isUnit.mpr iuB, mulVec_surjective_iff_isUnit.mpr iuB⟩,
    hI, ?_, ?_⟩
  · intro c
    rw [← hI, ← mulVec_mulVec]
    rfl
  · change 1 - S * A⁻¹ * Sᵀ = γ • B⁻¹
    calc
      _ = 1 - Q * B⁻¹ := by rw [Matrix.mul_assoc S A⁻¹, ← hI, ← Matrix.mul_assoc]
      _ = (B - Q) * B⁻¹ := by rw [Matrix.sub_mul, invB]
      _ = _ := by
        have h : B - Q = γ • (1 : Matrix (Fin m) (Fin m) ℝ) := by simp [B]
        rw [h, Matrix.smul_mul, Matrix.one_mul]
