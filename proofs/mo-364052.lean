import OMAStatements.S_mo_364052

open OMA.S_mo_364052 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_364052.main := by
  classical
  intro n μ _ _ k i j
  let signs : Idx n → ℝ := fun a => if a = 0 then -1 else 1
  let refl : Ortho n := ⟨Matrix.diagonal signs, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal_apply, Matrix.one_apply, signs, h]
    split <;> norm_num⟩
  have hr : refl.val.det = -1 := by
    simp [refl, Matrix.det_diagonal, signs, Finset.prod_ite]
  have hsign (U : Ortho n) : U.val.det = 1 ∨ U.val.det = -1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Idx n) ℝ).mp U.property)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    by_cases h₁ : U.val.det = 1
    · exact Or.inl h₁
    · right
      rcases mul_eq_zero.mp (show (U.val.det - 1) * (U.val.det + 1) = 0 by nlinarith) with h₂ | h₂
      · exact (h₁ (sub_eq_zero.mp h₂)).elim
      · linarith
  have hmeas : MeasurableSet (positive n) := by
    exact (measurableSet_singleton (1 : ℝ)).preimage
      (continuous_subtype_val.matrix_det).measurable
  have hcomp : (fun U : Ortho n => refl * U) ⁻¹' positive n = (positive n)ᶜ := by
    ext U
    change (refl.val * U.val).det = 1 ↔ ¬ U.val.det = 1
    rw [Matrix.det_mul, hr]
    rcases hsign U with h | h <;> norm_num [h]
  have half : μ.real (positive n) = 1/2 := by
    have h := measure_preimage_mul μ refl (positive n)
    rw [hcomp] at h
    have he := congrArg ENNReal.toReal h
    change μ.real (positive n)ᶜ = μ.real (positive n) at he
    rw [measureReal_compl hmeas] at he
    simp at he
    linarith
  have entry (U : Ortho n) (a b : Idx n) : ‖U.val a b‖ ≤ 1 := by
    have h := congrArg (fun M : Matrix (Idx n) (Idx n) ℝ => M a a)
      ((Matrix.mem_orthogonalGroup_iff (Idx n) ℝ).mp U.property)
    simp [Matrix.mul_apply] at h
    have hle := Finset.single_le_sum (f := fun s => U.val a s * U.val a s)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ b)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  let f := monomial i j
  let g (σ : Equiv.Perm (Idx n)) (U : Ortho n) := f U * ∏ a, U.val (σ a) a
  have bound {m : ℕ} (u v : Fin m → Idx n) (U : Ortho n) : ‖monomial u v U‖ ≤ 1 := by
    rw [monomial, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => entry _ _ _)
  have cont {m : ℕ} (u v : Fin m → Idx n) : Continuous (monomial u v) := by
    unfold monomial
    exact continuous_finsetProd _ fun a _ => continuous_subtype_val.matrix_elem _ _
  have hf : Integrable f μ := Integrable.of_bound (cont i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (bound i j))
  have hg (σ) : Integrable (g σ) μ := by
    apply Integrable.of_bound ((cont i j).mul (cont σ id)).aestronglyMeasurable 1
    filter_upwards with U
    change ‖f U * monomial σ id U‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (bound i j U) (norm_nonneg _) (bound σ id U)
  have expansion (U : Ortho n) :
      2 * (positive n).indicator f U = f U +
        ∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g σ U := by
    have hd := Matrix.det_apply' U.val
    have he : (∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g σ U) =
        U.val.det * f U := by
      rw [hd, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      dsimp [g]
      ring
    rw [he]
    rcases hsign U with h | h
    · rw [Set.indicator_of_mem (show U ∈ positive n from h), h]
      ring
    · rw [Set.indicator_of_notMem (show U ∉ positive n from by
            change U.val.det ≠ 1
            rw [h]
            norm_num), h]
      ring
  rw [half, div_div_eq_mul_div, div_one, mul_comm, ← integral_indicator hmeas,
    ← integral_const_mul]
  change (∫ U, 2 * (positive n).indicator f U ∂μ) = _
  simp_rw [expansion]
  have hs (σ : Equiv.Perm (Idx n)) : Integrable
      (fun U => ((Equiv.Perm.sign σ : ℤ) : ℝ) * g σ U) μ := (hg σ).const_mul _
  rw [integral_add hf (integrable_finsetSum _ (fun σ _ => hs σ)),
    integral_finsetSum _ (fun σ _ => hs σ)]
  simp_rw [integral_const_mul]
  rfl
