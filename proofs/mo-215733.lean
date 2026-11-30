import OMAStatements.S_mo_215733

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  classical
  intro n A hA r I output x
  simp only [output, I, mem_filter, mem_image, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, hx⟩
    exact ⟨hx, ⟨k, rfl⟩⟩
  · rintro ⟨hx, k, rfl⟩
    refine ⟨⟨k, fun i => ?_, rfl⟩, hx⟩
    have hdet : IsUnit A.det := hA ▸ isUnit_one
    let kR : Fin n → ℝ := fun i => (k i : ℝ)
    have hcoef : A⁻¹ *ᵥ (A *ᵥ kR) = kR := by
      rw [mulVec_mulVec, A.nonsing_inv_mul hdet, one_mulVec]
    apply abs_le.mp
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    change |kR i| ≤ _
    rw [← congrFun hcoef i]
    change |∑ j, A⁻¹ i j * (A *ᵥ kR) j| ≤ _
    calc
      _ ≤ ∑ j, |A⁻¹ i j * (A *ᵥ kR) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A⁻¹ i j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
