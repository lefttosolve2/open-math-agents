import OMAStatements.S_mo_227873
import Mathlib

/-!
The tolerance rank is the least rank of a matrix within the given distance, and it is attained.
At tolerance `0` the only candidate is the matrix itself. A matrix within `ε` of `B` is within
`ε + δ` of `A` by the triangle inequality, and symmetrically, which gives the two comparisons.
-/

open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  intro 𝕜 _ m n A B ε δ hε hδ hAB
  have spec : ∀ (M : Matrix (Fin m) (Fin n) 𝕜) (η : ℝ) (hη : 0 ≤ η),
      ∃ C : Matrix (Fin m) (Fin n) 𝕜, dist M C ≤ η ∧
        C.rank = OMA.S_mo_227873.toleranceRank M η hη := by
    intro M η hη
    classical
    unfold OMA.S_mo_227873.toleranceRank
    generalize_proofs h
    exact Nat.find_spec h
  have minl : ∀ (M : Matrix (Fin m) (Fin n) 𝕜) (η : ℝ) (hη : 0 ≤ η)
      (C : Matrix (Fin m) (Fin n) 𝕜), dist M C ≤ η →
        OMA.S_mo_227873.toleranceRank M η hη ≤ C.rank := by
    intro M η hη C hC
    classical
    unfold OMA.S_mo_227873.toleranceRank
    generalize_proofs h
    exact Nat.find_min' h ⟨C, hC, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC, hCr⟩ := spec A 0 le_rfl
    have hAC : A = C := dist_le_zero.mp hC
    rw [← hCr, ← hAC]
  · obtain ⟨C, hC, hCr⟩ := spec B ε hε
    rw [← hCr]
    exact minl A (ε + δ) _ C (by linarith [dist_triangle A B C])
  · obtain ⟨C, hC, hCr⟩ := spec A ε hε
    rw [← hCr]
    exact minl B (ε + δ) _ C (by linarith [dist_triangle B A C, dist_comm A B])
