import OMAStatements.S_mo_450720

open Quaternion OMA.S_mo_450720 in
theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have q0 : qi.re = 0 := rfl
  have q1 : qi.imI = 1 := rfl
  have q2 : qi.imJ = 0 := rfl
  have q3 : qi.imK = 0 := rfl
  have f0 : ∀ q : ℍ[ℝ], (φ q).re = q.re := fun q => rfl
  have f1 : ∀ q : ℍ[ℝ], (φ q).imI = -q.imI := fun q => rfl
  have f2 : ∀ q : ℍ[ℝ], (φ q).imJ = q.imJ := fun q => rfl
  have f3 : ∀ q : ℍ[ℝ], (φ q).imK = q.imK := fun q => rfl
  have hinv : qi⁻¹ = -qi := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, q0, q1, q2, q3, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one] <;> ring
  refine ⟨fun p q => ?_, fun r q => ?_, ?_, fun p q => ?_, fun q => ?_, fun q => ?_⟩
  · ext <;> simp only [f0, f1, f2, f3, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul] <;> ring
  · ext <;> simp only [f0, f1, f2, f3, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul] <;> ring
  · ext <;> simp only [f0, f1, f2, f3, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul] <;> ring
  · ext <;> simp only [f0, f1, f2, f3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring
  · ext <;> simp only [f0, f1, f2, f3, neg_neg]
  · rw [hinv]
    ext <;> simp only [f0, f1, f2, f3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, q0, q1, q2, q3] <;> ring
