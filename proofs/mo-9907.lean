import OMAStatements.S_mo_9907
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_9907 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_9907.main) := by
  intro hmain
  have hfd : FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℂ) :=
    Module.Finite.equiv (IntermediateField.botEquiv (F := ℚ) (E := ℂ)).toLinearEquiv.symm
  have hstar : ∀ z : ℂ, z ∈ (⊥ : IntermediateField ℚ ℂ) → star z ∈ (⊥ : IntermediateField ℚ ℂ) := by
    intro z hz
    rw [IntermediateField.mem_bot] at hz ⊢
    rcases hz with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    simp
  have hU_mem : HasEntriesIn (⊥ : IntermediateField ℚ ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [one_apply_eq]
    · simp [one_apply_ne hij]
  have hU_unitary : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
  have hM1 : DiagonalizesOver (⊥ : IntermediateField ℚ ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
    refine ⟨hU_mem, isUnit_one, fun _ => 1, fun _ => one_mem _, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [one_apply_ne hij]
  let M2 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
  have hM2_entries : HasEntriesIn (⊥ : IntermediateField ℚ ℂ) M2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M2]
  have hM2_unit : IsUnit M2 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M2.det = -2 := by
      simp [M2, Matrix.det_fin_two]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hM2 : DiagonalizesOver (⊥ : IntermediateField ℚ ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) M2 := by
    refine ⟨hM2_entries, hM2_unit, fun _ => 1, fun _ => one_mem _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M2]
  obtain ⟨L, hL⟩ := hmain ⊥ ⊥ hfd le_rfl hstar 2 1 hU_mem hU_unitary ⟨1, hM1⟩
  have hL1 : normalizationField (⊥ : IntermediateField ℚ ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = L :=
    hL 1 hM1
  have hL2 : normalizationField (⊥ : IntermediateField ℚ ℂ) M2 = L :=
    hL M2 hM2
  have hsq2_mem : (Real.sqrt 2 : ℂ) ∈ normalizationField (⊥ : IntermediateField ℚ ℂ) M2 := by
    apply IntermediateField.subset_adjoin
    show (M2ᴴ * M2).charpoly.IsRoot ((Real.sqrt 2 : ℂ) ^ 2)
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    rw [hsq]
    have hprod : M2ᴴ * M2 = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      all_goals norm_num
    rw [hprod, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    simp [Matrix.det_fin_two]
  rw [hL2, ← hL1] at hsq2_mem
  have hbot : normalizationField (⊥ : IntermediateField ℚ ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = ⊥ := by
    rw [normalizationField, IntermediateField.adjoin_eq_bot_iff]
    intro z hz
    simp only [Set.mem_ofPred_eq, conjTranspose_one, mul_one, Polynomial.IsRoot.def,
      Matrix.eval_charpoly] at hz
    have hdet : ((scalar (Fin 2)) (z ^ 2) - 1).det = (z ^ 2 - 1) ^ 2 := by
      simp [Matrix.det_fin_two]
      ring
    rw [hdet] at hz
    have hz2 : z ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hz_pm : z = 1 ∨ z = -1 := sq_eq_one_iff.mp hz2
    rcases hz_pm with rfl | rfl
    · exact one_mem _
    · exact neg_mem (one_mem _)
  rw [hbot, IntermediateField.mem_bot] at hsq2_mem
  rcases hsq2_mem with ⟨⟨q, hq⟩, hEq⟩
  rw [IntermediateField.mem_bot] at hq
  rcases hq with ⟨r, rfl⟩
  simp only [IntermediateField.algebraMap_apply, eq_ratCast] at hEq
  have hr : (r : ℝ) = Real.sqrt 2 := by
    exact_mod_cast hEq
  exact irrational_sqrt_two ⟨r, hr⟩
