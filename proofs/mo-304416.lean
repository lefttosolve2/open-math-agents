import OMAStatements.S_mo_304416
open Fin
open Real

open Matrix OMA.S_mo_304416

noncomputable def rotationX (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, cos t, -sin t; 0, sin t, cos t]

noncomputable def rotationY (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos t, 0, sin t; 0, 1, 0; -sin t, 0, cos t]

theorem rotationX_mem (t : ℝ) :
    rotationX t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationX, Matrix.mul_apply, sum_univ_three] <;>
      nlinarith [sin_sq_add_cos_sq t]
  · simp [rotationX, det_fin_three]
    nlinarith [sin_sq_add_cos_sq t]

theorem rotationY_mem (t : ℝ) :
    rotationY t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationY, Matrix.mul_apply, sum_univ_three] <;>
      nlinarith [sin_sq_add_cos_sq t]
  · simp [rotationY, det_fin_three]
    nlinarith [sin_sq_add_cos_sq t]

theorem vecEntryTwo {R : Type*} (a b c : R) : ![a, b, c] (2 : Fin 3) = c := rfl

theorem OMA.solution : type_of% @OMA.S_mo_304416.main := by
  constructor
  · intro x axis v hx hv
    rw [area, rotationField, cross_cross_eq_smul_sub_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hx, hv]
    simp
  · refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_⟩
    · norm_num [sum_univ_three, dotProduct, vecEntryTwo]
    · refine ⟨rotationX, rotationX_mem, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationX]
      · apply hasDerivAt_pi.2
        intro i
        fin_cases i
        · simpa [rotationX, rotationField, cross_apply, mulVec, dotProduct,
            sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · convert (hasDerivAt_sin 0).neg using 1 <;>
            simp [rotationX, rotationField, cross_apply, mulVec, dotProduct,
              sum_univ_three] <;> rfl
        · simpa [rotationX, rotationField, cross_apply, mulVec, dotProduct,
            sum_univ_three] using (hasDerivAt_cos 0)
    · refine ⟨rotationY, rotationY_mem, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationY]
      · apply hasDerivAt_pi.2
        intro i
        fin_cases i
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            sum_univ_three] using (hasDerivAt_sin 0)
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            sum_univ_three] using (hasDerivAt_cos 0)
    · norm_num [area, rotationField, cross_apply, dotProduct, sum_univ_three, vecEntryTwo]
