import OMAStatements.S_mo_309980

open OMA.S_mo_309980 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_309980.main := by
  constructor
  · intro n A _ hA
    let j : Fin n → ℝ := fun _ => 1
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have hsolve (x : Fin n → ℝ) (hx : A *ᵥ x = j) :
        x = A⁻¹ *ᵥ j := by
      rw [← hx, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
    have hval (i : Fin n) :
        (A⁻¹ *ᵥ j) i = (A.updateCol i j).det / A.det := by
      have h := congrFun (det_smul_inv_mulVec_eq_cramer A j hunit) i
      exact (eq_div_iff hA).mpr (by simpa [cramer_apply, mul_comm] using h)
    have hsign (i : Fin n) :
        0 ≤ (A.updateCol i j).det / A.det ↔ 0 ≤ A.det * (A.updateCol i j).det := by
      rw [div_nonneg_iff, mul_nonneg_iff]
      tauto
    have hpositive (i : Fin n) :
        0 < (A.updateCol i j).det / A.det ↔ 0 < A.det * (A.updateCol i j).det := by
      rw [div_pos_iff, mul_pos_iff]
      tauto
    have hinv : A *ᵥ (A⁻¹ *ᵥ j) = j := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    constructor
    · constructor
      · rintro ⟨x, hx, hAx⟩ i
        have h := hx i
        rw [hsolve x hAx, hval] at h
        exact (hsign i).mp h
      · intro hs
        refine ⟨A⁻¹ *ᵥ j, fun i => ?_, hinv⟩
        rw [hval]
        exact (hsign i).mpr (hs i)
    · constructor
      · rintro ⟨x, hx, hAx⟩ i
        have h := hx i
        rw [hsolve x hAx, hval] at h
        exact (hpositive i).mp h
      · intro hs
        refine ⟨A⁻¹ *ᵥ j, fun i => ?_, hinv⟩
        rw [hval]
        exact (hpositive i).mpr (hs i)
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    refine ⟨A, ⟨?_, ?_⟩, ?_, ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩,
      ![1, 0], ?_, 0, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · intro i
      fin_cases i <;> rfl
    · norm_num [A, det_fin_two]
    · funext i
      fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · norm_num [A, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
