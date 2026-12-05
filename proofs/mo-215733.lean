import OMAStatements.S_mo_215733
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hA r I output x
  simp only [output, Finset.mem_filter, Finset.mem_image, I, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hx⟩
    exact ⟨hx, k, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    refine ⟨⟨k, ?_, rfl⟩, hx⟩
    intro i
    have hinv : A⁻¹ *ᵥ (A *ᵥ (fun i => (k i : ℝ))) = fun i => (k i : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one),
        Matrix.one_mulVec]
    have hki : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have h2 := congrFun hinv i
      rw [← h2]
      simp only [Matrix.mulVec, dotProduct]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h1 : |k i| ≤ r i := by
      rw [show r i = ⌊∑ j, |A⁻¹ i j|⌋ from rfl, Int.le_floor]
      push_cast
      exact hki
    exact abs_le.mp h1
