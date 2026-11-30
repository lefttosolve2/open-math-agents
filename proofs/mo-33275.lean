import OMAStatements.S_mo_33275
import Mathlib

open Submodule Set InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_33275.main := by
  intro 𝕜 _ m a b U V hU _hV
  dsimp only
  set R : Fin b → EuclideanSpace 𝕜 (Fin m) := fun j => V j - ∑ i, inner 𝕜 (U i) (V j) • U i
  set Q : Fin b → EuclideanSpace 𝕜 (Fin m) := gramSchmidtNormed 𝕜 R
  set W : {j // Q j ≠ 0} → EuclideanSpace 𝕜 (Fin m) := fun j => Q j
  have hW_orth : Orthonormal 𝕜 W := gramSchmidtNormed_orthonormal' R
  have hspan_WQ : span 𝕜 (range W) = span 𝕜 (range Q) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨j, rfl⟩
      exact subset_span ⟨j.1, rfl⟩
    · rw [span_le]
      rintro _ ⟨j, rfl⟩
      by_cases h0 : Q j = 0
      · rw [h0]; exact zero_mem _
      · exact subset_span ⟨⟨j, h0⟩, rfl⟩
  have hspan_QR : span 𝕜 (range Q) = span 𝕜 (range R) :=
    (span_gramSchmidtNormed_range (𝕜 := 𝕜) R).trans (span_gramSchmidt 𝕜 R)
  have hspan_WR : span 𝕜 (range W) = span 𝕜 (range R) := hspan_WQ.trans hspan_QR
  have hUR_inner : ∀ i j, inner 𝕜 (U i) (R j) = 0 := by
    intro i j
    simp only [R, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K, hU.1 i]
    · intro k _ hki
      rw [hU.2 (Ne.symm hki), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hUW_inner : ∀ i j, inner 𝕜 (U i) (W j) = 0 := by
    intro i j
    have hmem : W j ∈ span 𝕜 (range R) := hspan_WR ▸ subset_span ⟨j, rfl⟩
    have hle : span 𝕜 (range R) ≤ (𝕜 ∙ U i)ᗮ := by
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hUR_inner i k
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hmem))
  constructor
  · constructor
    · rintro (i | j)
      · exact hU.1 i
      · exact hW_orth.1 j
    · rintro (i | i) (j | j) hij
      · exact hU.2 (fun h => hij (congrArg Sum.inl h))
      · exact hUW_inner i j
      · dsimp only [Sum.elim]
        rw [← inner_conj_symm, hUW_inner j i, map_zero]
      · exact hW_orth.2 (fun h => hij (congrArg Sum.inr h))
  · rw [span_union, span_union, hspan_WR]
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [span_le]
      rintro _ ⟨j, rfl⟩
      exact sub_mem (Submodule.mem_sup_right (subset_span ⟨j, rfl⟩))
        (sum_mem fun i _ => smul_mem _ _ (Submodule.mem_sup_left (subset_span ⟨i, rfl⟩)))
    · apply sup_le le_sup_left
      rw [span_le]
      rintro _ ⟨j, rfl⟩
      have hVeq : V j = R j + ∑ i, inner 𝕜 (U i) (V j) • U i := by simp [R]
      rw [hVeq]
      exact add_mem (Submodule.mem_sup_right (subset_span ⟨j, rfl⟩))
        (sum_mem fun i _ => smul_mem _ _ (Submodule.mem_sup_left (subset_span ⟨i, rfl⟩)))
