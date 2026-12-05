import OMAStatements.S_mo_404604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hX : ∀ c, X c = ∑ i, c i • z i.castSucc := fun c => by
    simp [X, LinearMap.sum_apply]
  have hY : ∀ c, Y c = ∑ i, c i • z i.succ := fun c => by
    simp [Y, LinearMap.sum_apply]
  have hF : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → A.comp X = Y := by
    intro A hA
    refine LinearMap.ext fun c => ?_
    simp [hX, hY, map_sum, map_smul, hA]
  have hEX : ∀ i : Fin m, X (Pi.single i 1) = z i.castSucc := by
    intro i
    rw [hX]
    simp [Pi.single_apply, ite_smul]
  have hEY : ∀ i : Fin m, Y (Pi.single i 1) = z i.succ := by
    intro i
    rw [hY]
    simp [Pi.single_apply, ite_smul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA⟩ c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← hF A hA, LinearMap.comp_apply, hc, map_zero]
  · intro hker
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective X.rangeRestrict
      (LinearMap.range_rangeRestrict X)
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range X).subtype
      (Submodule.ker_subtype _)
    have key : ∀ c, (Y.comp (s.comp π)) (X c) = Y c := by
      intro c
      have h1 : π (X c) = ⟨X c, LinearMap.mem_range_self X c⟩ := by
        have := LinearMap.congr_fun hπ ⟨X c, LinearMap.mem_range_self X c⟩
        simpa using this
      have h2 : X (s ⟨X c, LinearMap.mem_range_self X c⟩) = X c := by
        have := LinearMap.congr_fun hs ⟨X c, LinearMap.mem_range_self X c⟩
        have := congrArg Subtype.val this
        simpa using this
      have h3 : s ⟨X c, LinearMap.mem_range_self X c⟩ - c ∈ LinearMap.ker X := by
        rw [LinearMap.mem_ker, map_sub, h2, sub_self]
      have h4 := hker h3
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h4]
    refine ⟨Y.comp (s.comp π), fun i => ?_⟩
    rw [← hEX i, key, hEY]
  · intro A P G hA hXG hPP hnorm
    have h1 : Y.comp G = A.comp P := by
      rw [← hF A hA, LinearMap.comp_assoc, hXG]
    refine ⟨h1, fun ε hε => ⟨fun h u hu => ?_, fun h u => ?_⟩⟩
    · have := h u
      rw [h1, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, sub_zero] at this
      exact this
    · have hw : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have := LinearMap.congr_fun hPP u
        rw [LinearMap.comp_apply] at this
        rw [this, sub_self]
      have := h _ hw
      rw [h1, LinearMap.comp_apply, ← map_sub]
      exact this.trans (mul_le_mul_of_nonneg_left (hnorm u) hε)
