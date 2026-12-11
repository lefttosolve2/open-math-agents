import OMAStatements.S_mo_310493

open OMA.S_mo_310493
open scoped BigOperators

private lemma halfWeight_sq_aux (t : ℝ) :
    halfWeight t ^ 2 = eigenvalue t := by
  unfold halfWeight eigenvalue
  rw [pow_two, ← Complex.exp_add]
  congr 1
  ring

private lemma halfWeight_ne_zero_aux (t : ℝ) : halfWeight t ≠ 0 := by
  exact Complex.exp_ne_zero _

private lemma eigenvalue_eq_aux (t : ℝ) :
    eigenvalue t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [eigenvalue, Complex.exp_mul_I]
  simp

private lemma eigenvalue_inv_eq_aux (t : ℝ) :
    (eigenvalue t)⁻¹ = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  rw [eigenvalue, ← Complex.exp_neg]
  have harg : -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

private lemma rotation_det_aux (t : ℝ) :
    (1 - rotationPlane t).det = 2 - 2 * Real.cos t := by
  classical
  simp [rotationPlane, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma det_one_sub_rotation_cast_aux (t : ℝ) :
    (((1 - rotationPlane t).det : ℝ) : ℂ) =
      (1 - eigenvalue t) * (1 - (eigenvalue t)⁻¹) := by
  rw [rotation_det_aux, eigenvalue_inv_eq_aux, eigenvalue_eq_aux]
  push_cast
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have htrig : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have hI : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination (Real.sin t : ℂ) ^ 2 * hI - htrig

private lemma det_one_sub_blockDiagonal_aux {n : ℕ} (t : Fin n → ℝ) :
    (1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det =
      ∏ j, (1 - rotationPlane (t j)).det := by
  classical
  calc
    (1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det =
        (Matrix.blockDiagonal
          (fun j => (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotationPlane (t j))).det := by
      congr 1
      ext ⟨i, j⟩ ⟨k, l⟩
      by_cases hjl : j = l
      · subst l
        by_cases hik : i = k
        · subst k
          simp [Matrix.blockDiagonal, Matrix.one_apply]
        · simp [Matrix.blockDiagonal, Matrix.one_apply, hik]
      · simp [Matrix.blockDiagonal, Matrix.one_apply, hjl]
    _ = _ := by
      rw [Matrix.det_blockDiagonal]

private lemma det_block_cast_aux {n : ℕ} (t : Fin n → ℝ) :
    (((1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det : ℝ) : ℂ) =
      ∏ j, (1 - eigenvalue (t j)) * (1 - (eigenvalue (t j))⁻¹) := by
  rw [det_one_sub_blockDiagonal_aux]
  push_cast
  apply Finset.prod_congr rfl
  intro j _
  exact det_one_sub_rotation_cast_aux (t j)

private lemma spinSupertrace_factor_aux {n : ℕ} (t : Fin n → ℝ) (s : Bool) :
    spinSupertrace t s =
      (if s then -1 else 1) *
        ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) := by
  classical
  unfold spinSupertrace
  congr 1
  have h := (Finset.prod_univ_sum
    (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun (j : Fin n) (b : Bool) =>
      if b then -halfWeight (t j) else (halfWeight (t j))⁻¹)).symm
  have hpi :
      Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset Bool)) =
        (Finset.univ : Finset (Fin n → Bool)) := by
    ext b
    simp
  rw [hpi] at h
  simpa [sub_eq_add_neg, add_comm] using h

private lemma plane_ratio_aux (t : ℝ) (ht : eigenvalue t ≠ 1) :
    ((halfWeight t)⁻¹ - halfWeight t) /
        ((1 - eigenvalue t) * (1 - (eigenvalue t)⁻¹)) =
      halfWeight t / (eigenvalue t - 1) := by
  have hden : eigenvalue t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have h1eig : (1 : ℂ) - eigenvalue t ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm ht)
  have heinv : (eigenvalue t)⁻¹ ≠ 1 := by
    intro h
    apply ht
    have hi := congrArg (fun z : ℂ => z⁻¹) h
    simpa using hi
  have h1inv : (1 : ℂ) - (eigenvalue t)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm heinv)
  apply (div_eq_div_iff (mul_ne_zero h1eig h1inv) hden).2
  rw [← halfWeight_sq_aux t]
  field_simp [halfWeight_ne_zero_aux] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_310493.main := by
  classical
  intro k t s ht
  let μ : Fin (k + 1) → ℂ := fun j =>
    if s && (j == 0) then -halfWeight (t j) else halfWeight (t j)
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro j
    rfl
  · intro j
    simp only [μ]
    split
    · simpa only [neg_sq] using halfWeight_sq_aux (t j)
    · exact halfWeight_sq_aux (t j)
  · have hμprod :
        (∏ j, μ j) = (if s then -1 else 1) * ∏ j, halfWeight (t j) := by
      cases s
      · simp [μ]
      · simp [μ, Fin.prod_univ_succ]
    rw [spinSupertrace_factor_aux, det_block_cast_aux]
    calc
      ((if s then -1 else 1) * ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j))) /
            ∏ j, (1 - eigenvalue (t j)) * (1 - (eigenvalue (t j))⁻¹) =
          (if s then -1 else 1) *
            ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) /
              ((1 - eigenvalue (t j)) * (1 - (eigenvalue (t j))⁻¹)) := by
        simp only [Finset.prod_div_distrib]
        ring
      _ = (if s then -1 else 1) *
            ∏ j, halfWeight (t j) / (eigenvalue (t j) - 1) := by
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        exact plane_ratio_aux (t j) (ht j)
      _ = ∏ j, μ j / (eigenvalue (t j) - 1) := by
        simp only [Finset.prod_div_distrib]
        rw [hμprod]
        ring
