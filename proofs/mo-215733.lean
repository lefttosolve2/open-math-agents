import OMAStatements.S_mo_215733
import Mathlib

-- Credit: @Oceanswave

/-!
# Exact Enumeration of Lattice Points in the Unit Cube

Given an `n × n` real matrix `A` with `det A = 1`, every integer vector `k : Fin n → ℤ`
whose image `x = A *ᵥ k` lies in `[-1, 1]^n` satisfies `k = A⁻¹ *ᵥ x`, hence
`|k i| ≤ ∑ j, |A⁻¹ i j|` and `k i ∈ [-⌊∑ j, |A⁻¹ i j|⌋, ⌊∑ j, |A⁻¹ i j|⌋]` for all `i`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet
  dsimp only
  intro x
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (hdet.symm ▸ isUnit_one)
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨himg, hbox⟩
    rw [Finset.mem_image] at himg
    rcases himg with ⟨k, -, rfl⟩
    exact ⟨hbox, k, rfl⟩
  · rintro ⟨hbox, k, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hbox⟩
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hk : (k i : ℝ) = (A⁻¹ *ᵥ (A *ᵥ fun j => (k j : ℝ))) i := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have habs : |(k i : ℝ)| ≤ ∑ j : Fin n, |A⁻¹ i j| := by
      rw [hk, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin n, A⁻¹ i j * (A *ᵥ fun m => (k m : ℝ)) j|
          ≤ ∑ j : Fin n, |A⁻¹ i j * (A *ᵥ fun m => (k m : ℝ)) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |A⁻¹ i j| * |(A *ᵥ fun m => (k m : ℝ)) j| := by
            simp_rw [abs_mul]
        _ ≤ ∑ j : Fin n, |A⁻¹ i j| * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbox j) (abs_nonneg _)
        _ = ∑ j : Fin n, |A⁻¹ i j| := by
            simp only [mul_one]
    have hbounds := abs_le.mp habs
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [hbounds.1])
    · exact Int.le_floor.mpr hbounds.2
