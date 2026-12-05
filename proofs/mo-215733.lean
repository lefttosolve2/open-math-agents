import OMAStatements.S_mo_215733

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet r I output x
  have hunit : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  simp only [output, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, -, rfl⟩, hx⟩
    exact ⟨hx, k, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    refine ⟨⟨k, ?_, rfl⟩, hx⟩
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hki : (k i : ℝ) = (A⁻¹ *ᵥ (A *ᵥ fun j => (k j : ℝ))) i := by
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    have habs : |(k i : ℝ)| ≤ ∑ j : Fin n, |A⁻¹ i j| := by
      rw [hki]
      change |∑ j : Fin n, A⁻¹ i j * (A *ᵥ fun l => (k l : ℝ)) j| ≤ ∑ j : Fin n, |A⁻¹ i j|
      calc |∑ j : Fin n, A⁻¹ i j * (A *ᵥ fun l => (k l : ℝ)) j|
          ≤ ∑ j : Fin n, |A⁻¹ i j * (A *ᵥ fun l => (k l : ℝ)) j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |A⁻¹ i j| * |(A *ᵥ fun l => (k l : ℝ)) j| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin n, |A⁻¹ i j| * 1 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
        _ = ∑ j : Fin n, |A⁻¹ i j| := by simp
    have hupper : k i ≤ r i := by
      rw [Int.le_floor]
      exact le_trans (le_abs_self _) habs
    have hlower : -r i ≤ k i := by
      have : -k i ≤ r i := by
        rw [Int.le_floor]
        have : ((-k i : ℤ) : ℝ) = -(k i : ℝ) := by push_cast; ring
        rw [this]
        exact le_trans (neg_le_abs _) habs
      omega
    exact ⟨hlower, hupper⟩
