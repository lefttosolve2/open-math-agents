import OMAStatements.S_mo_215733

namespace OMA.P_mo_215733

open Matrix

/-- Every integer lattice point `A *ᵥ k` lying in `[-1, 1]^n` satisfies `‖k‖_∞ ≤ ‖A⁻¹‖_∞`,
so the filtered image of the finite integer box `∏ i, [-⌊‖(A⁻¹)ᵢ‖₁⌋, ⌊‖(A⁻¹)ᵢ‖₁⌋]` contains
every such lattice point. -/
theorem solution_main : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet
  dsimp only
  intro x
  constructor
  · intro hx
    rw [Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨k, _, rfl⟩, hxbox⟩
    exact ⟨hxbox, k, rfl⟩
  · rintro ⟨hxbox, k, rfl⟩
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨k, ?_, rfl⟩, hxbox⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hunit : IsUnit A.det := by
      rw [hdet]
      exact isUnit_one
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hkvec : A⁻¹ *ᵥ (A *ᵥ (fun l => (k l : ℝ))) = fun l => (k l : ℝ) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hk_eq : (k i : ℝ) = ∑ j, A⁻¹ i j * (A *ᵥ (fun l => (k l : ℝ))) j := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hkvec i).symm
    have hbound : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [hk_eq]
      calc |∑ j, A⁻¹ i j * (A *ᵥ (fun l => (k l : ℝ))) j|
          ≤ ∑ j, |A⁻¹ i j * (A *ᵥ (fun l => (k l : ℝ))) j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |A⁻¹ i j| * |(A *ᵥ (fun l => (k l : ℝ))) j| := by
            simp_rw [abs_mul]
        _ ≤ ∑ j, |A⁻¹ i j| * 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hxbox j) (abs_nonneg _)
        _ = ∑ j, |A⁻¹ i j| := by simp
    have hpos : (k i : ℝ) ≤ ∑ j, |A⁻¹ i j| := le_trans (le_abs_self _) hbound
    have hneg : ((-k i : ℤ) : ℝ) ≤ ∑ j, |A⁻¹ i j| := by
      simpa using le_trans (neg_le_abs _) hbound
    exact ⟨neg_le.mp (Int.le_floor.mpr hneg), Int.le_floor.mpr hpos⟩

end OMA.P_mo_215733

theorem OMA.solution : type_of% @OMA.S_mo_215733.main :=
  OMA.P_mo_215733.solution_main
