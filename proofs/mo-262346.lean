import OMAStatements.S_mo_262346
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block R
  have hR : ∀ i j, R i j = if block i = block j then 1 else 0 := by
    intro i j
    simp [R, Matrix.submatrix_apply, Matrix.one_apply]
  have hRe : R = (Matrix.of fun (i : Fin p) (k : Fin q) => (if block i = k then (1:ℝ) else 0)) *
      (Matrix.of fun (i : Fin p) (k : Fin q) => (if block i = k then (1:ℝ) else 0))ᵀ := by
    ext i j
    rw [hR]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    by_cases h : block i = block j
    · simp [h]
    · rw [if_neg h]; symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases h1 : block i = k
      · have : block j ≠ k := fun h2 => h (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRe]; exact by simpa using Matrix.posSemidef_self_mul_conjTranspose (Matrix.of fun (i : Fin p) (k : Fin q) => (if block i = k then (1:ℝ) else 0))
  · rw [hRe]
    calc _ ≤ _ := Matrix.rank_mul_le_left _ _
      _ ≤ _ := by simpa using Matrix.rank_le_width (Matrix.of fun (i : Fin p) (k : Fin q) => (if block i = k then (1:ℝ) else 0))
  · intro i; rw [hR]; simp
  · intro i j h; rw [hR]; simp [h]
