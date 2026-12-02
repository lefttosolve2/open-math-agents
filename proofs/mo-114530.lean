import OMAStatements.S_mo_114530

open OMA.S_mo_114530 in
theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S h
  set e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1 with he_def
  have he : e ∈ AbsSumOne n := by
    simp [AbsSumOne, e, Pi.single_apply, apply_ite]
  have hne : -e ∈ AbsSumOne n := by
    simp [AbsSumOne, e, Pi.single_apply, apply_ite]
  rw [← h] at he hne
  obtain ⟨y1, h1A, h1E⟩ := he
  obtain ⟨y2, h2A, h2E⟩ := hne
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • (y1 + y2), fun i => ?_, fun j => ?_⟩
    · have a := h1A i
      have b := h2A i
      simp only [Matrix.mulVec_neg, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at a b ⊢
      linarith
    · have a := h1E j
      have b := h2E j
      simp only [Matrix.mulVec_neg, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at a b ⊢
      linarith
  rw [h] at h0
  simp [AbsSumOne] at h0
