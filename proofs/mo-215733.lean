import OMAStatements.S_mo_215733
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hA r I output x
  simp only [output, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, -, hk⟩, hx⟩; exact ⟨hx, k, hk⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, ?_, hk⟩, hx⟩
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hA]; exact isUnit_one)
    have hkx : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have := congrFun hkx i
      rw [this, Matrix.mulVec, dotProduct]
      calc |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A⁻¹ i j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h2 : |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋ := Int.le_floor.mpr (by push_cast; exact hb)
    exact abs_le.mp h2
