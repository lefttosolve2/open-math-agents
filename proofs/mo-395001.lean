import OMAStatements.S_mo_395001

open OMA.S_mo_395001 Polynomial

/-- The column swap matrix. -/
noncomputable def swapW : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

lemma swapW_val : (swapW : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] := by
  simp [swapW]

lemma det_swapW : ((swapW : Matrix (Fin 2) (Fin 2) ℂ)).det = -1 := by
  rw [swapW_val]; simp [Matrix.det_fin_two]

lemma ent_mul_swap (g : GL2) (i : Fin 2) :
    ent (g * swapW) i 0 = ent g i 1 ∧ ent (g * swapW) i 1 = ent g i 0 := by
  unfold ent
  rw [Units.val_mul, swapW_val]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma detInv_mul_swap (g : GL2) : detInv (g * swapW) = - detInv g := by
  unfold detInv
  rw [Units.val_mul, Matrix.det_mul, det_swapW]
  simp [mul_neg, mul_one]

/-- The subalgebra of functions invariant under right multiplication by the swap. -/
noncomputable def swapInv : Subalgebra ℂ (GL2 → ℂ) where
  carrier := {f | ∀ g, f (g * swapW) = f g}
  mul_mem' := by
    intro a b ha hb g
    simp [ha g, hb g]
  add_mem' := by
    intro a b ha hb g
    simp [ha g, hb g]
  algebraMap_mem' := by
    intro r g
    simp

lemma matCoeffs_sub (k : ℕ) (hk : Even k) : matCoeffs k ⊆ (swapInv : Set (GL2 → ℂ)) := by
  rintro f ⟨i, rfl⟩ g
  have h1 := ent_mul_swap g 0
  have h2 := ent_mul_swap g 1
  show detInv (g * swapW) ^ k * ((C (ent (g * swapW) 0 0) * X + C (ent (g * swapW) 1 0)) ^ k *
      (C (ent (g * swapW) 0 1) * X + C (ent (g * swapW) 1 1)) ^ k).coeff i =
    detInv g ^ k * ((C (ent g 0 0) * X + C (ent g 1 0)) ^ k *
      (C (ent g 0 1) * X + C (ent g 1 1)) ^ k).coeff i
  rw [h1.1, h1.2, h2.1, h2.2, detInv_mul_swap, hk.neg_pow,
    mul_comm ((C (ent g 0 1) * X + C (ent g 1 1)) ^ k)]

lemma adjoin_le_swapInv (k : ℕ) (hk : Even k) :
    Algebra.adjoin ℂ (matCoeffs k) ≤ swapInv :=
  Algebra.adjoin_le (matCoeffs_sub k hk)

lemma ent_mul_diag (g t : GL2) (h1 : ent t 0 1 = 0) (h2 : ent t 1 0 = 0) :
    ent (g * t) 0 0 = ent g 0 0 * ent t 0 0 ∧ ent (g * t) 1 1 = ent g 1 1 * ent t 1 1 := by
  unfold ent at *
  rw [Units.val_mul]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

lemma detInv_mul_diag (g t : GL2) (h1 : ent t 0 1 = 0) (h2 : ent t 1 0 = 0) :
    detInv (g * t) = detInv g * (ent t 0 0 * ent t 1 1)⁻¹ := by
  have hd : ((t : Matrix (Fin 2) (Fin 2) ℂ)).det = ent t 0 0 * ent t 1 1 := by
    rw [Matrix.det_fin_two]
    unfold ent at h1 h2 ⊢
    rw [h1, h2]
    simp
  unfold detInv
  rw [Units.val_mul, Matrix.det_mul, mul_inv, hd]

lemma ent_diag_ne (t : GL2) (h1 : ent t 0 1 = 0) (h2 : ent t 1 0 = 0) :
    ent t 0 0 * ent t 1 1 ≠ 0 := by
  have hdet : ((t : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    have := t.isUnit.map Matrix.detMonoidHom
    exact this.ne_zero
  unfold ent at *
  rw [Matrix.det_fin_two, h1, h2] at hdet
  simpa using hdet

theorem OMA.solution : type_of% @OMA.S_mo_395001.main := by
  intro k hk _
  refine ⟨fun g => ent g 0 0 * ent g 1 1 * detInv g, ?_, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact Algebra.subset_adjoin (Or.inl ⟨0, 0, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨1, 1, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr rfl)
  · intro g t h1 h2
    have hne := ent_diag_ne t h1 h2
    obtain ⟨e1, e2⟩ := ent_mul_diag g t h1 h2
    simp only [e1, e2, detInv_mul_diag g t h1 h2]
    have h3 : ent t 0 0 ≠ 0 := left_ne_zero_of_mul hne
    have h4 : ent t 1 1 ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  · intro hmem
    have := adjoin_le_swapInv k hk hmem 1
    simp only [one_mul] at this
    simp [ent, detInv, swapW_val] at this
