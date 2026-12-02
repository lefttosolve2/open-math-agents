import OMAStatements.S_mo_215733

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hA
  dsimp only
  intro x
  classical
  simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, hx⟩
    exact ⟨hx,k,rfl⟩
  · rintro ⟨hx,k,hk⟩
    refine ⟨⟨k, fun i ↦ ?_, hk⟩, hx⟩
    have hi : IsUnit A.det := by rw [hA]; exact isUnit_one
    have he : (fun i ↦ (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, mulVec_mulVec, Matrix.nonsing_inv_mul _ hi, one_mulVec]
    have hbound : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [congrFun he i, mulVec, dotProduct]
      calc
        _ ≤ ∑ j, |A⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have hfloor : |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hbound)
    exact abs_le.1 hfloor
