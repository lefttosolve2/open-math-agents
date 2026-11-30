import OMAStatements.S_mo_33275
import Mathlib

open Submodule Set InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_33275.main := by
  intro 𝕜 _ m a b U V hU hV
  classical
  set R : Fin b → EuclideanSpace 𝕜 (Fin m) :=
    fun j => V j - ∑ i, inner 𝕜 (U i) (V j) • U i with hRdef
  set Q := gramSchmidtNormed 𝕜 R with hQdef
  show Orthonormal 𝕜 (Sum.elim U (fun j : {j // Q j ≠ 0} => Q j)) ∧
    span 𝕜 (range U ∪ range (fun j : {j // Q j ≠ 0} => Q j)) = span 𝕜 (range U ∪ range V)
  have hUR : ∀ i j, inner 𝕜 (U i) (R j) = 0 := by
    intro i j
    simp only [R, inner_sub_right]
    rw [hU.inner_right_sum (fun k => inner 𝕜 (U k) (V j)) (Finset.mem_univ i), sub_self]
  have hQspan : ∀ j, Q j ∈ span 𝕜 (range R) := by
    intro j
    have : Q j ∈ span 𝕜 (range Q) := subset_span ⟨j, rfl⟩
    rwa [hQdef, span_gramSchmidtNormed_range, span_gramSchmidt] at this
  have hUQ : ∀ i j, inner 𝕜 (U i) (Q j) = 0 := by
    intro i j
    suffices key : ∀ x ∈ span 𝕜 (range R), inner 𝕜 (U i) x = 0 from key _ (hQspan j)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hUR i k
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hW := gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) R
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i | j)
    · exact hU.1 i
    · exact hW.1 ⟨j.1, j.2⟩
  · rintro (i | i) (j | j) hij
    · exact hU.2 (fun h => hij (congrArg Sum.inl h))
    · exact hUQ i j.1
    · show inner 𝕜 (Q i.1) (U j) = 0
      rw [inner_eq_zero_symm]; exact hUQ j i.1
    · exact hW.2 (i := ⟨i.1, i.2⟩) (j := ⟨j.1, j.2⟩)
        (fun h => hij (congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h))))
  · rw [span_union, span_union]
    have hWR : span 𝕜 (range (fun j : {j // Q j ≠ 0} => Q j)) = span 𝕜 (range R) := by
      rw [← span_gramSchmidt (𝕜 := 𝕜) R, ← span_gramSchmidtNormed_range, ← hQdef]
      apply le_antisymm
      · apply span_mono; rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩
      · rw [span_le]; rintro _ ⟨j, rfl⟩
        by_cases hj : Q j = 0
        · rw [hj]; exact zero_mem _
        · exact subset_span ⟨⟨j, hj⟩, rfl⟩
    rw [hWR]
    have hsumU : ∀ j, (∑ i, inner 𝕜 (U i) (V j) • U i) ∈ span 𝕜 (range U) :=
      fun j => Submodule.sum_mem _ (fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [span_le]; rintro _ ⟨j, rfl⟩
      exact sub_mem (mem_sup_right (subset_span ⟨j, rfl⟩)) (mem_sup_left (hsumU j))
    · apply sup_le le_sup_left
      rw [span_le]; rintro _ ⟨j, rfl⟩
      have : V j = R j + ∑ i, inner 𝕜 (U i) (V j) • U i := by simp [R]
      rw [SetLike.mem_coe, this]
      exact add_mem (mem_sup_right (subset_span ⟨j, rfl⟩)) (mem_sup_left (hsumU j))
