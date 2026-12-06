import OMAStatements.S_mo_404604

namespace OMA.X_mo_404604

/-- A linear map whose kernel contains the kernel of another factors through it. -/
lemma exists_factor {V W E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup E] [Module ℝ E] (X : V →ₗ[ℝ] E) (Y : V →ₗ[ℝ] W)
    (h : LinearMap.ker X ≤ LinearMap.ker Y) : ∃ A : E →ₗ[ℝ] W, ∀ c, A (X c) = Y c := by
  let f : LinearMap.range X →ₗ[ℝ] W :=
    ((LinearMap.ker X).liftQ Y h).comp (X.quotKerEquivRange.symm : _ →ₗ[ℝ] _)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun c => ?_⟩
  have h1 : g (X c) = f ⟨X c, LinearMap.mem_range_self X c⟩ := by
    rw [← hg]; rfl
  rw [h1]
  simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  simp

end OMA.X_mo_404604

open OMA.X_mo_404604 in
theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hX : ∀ c : Fin m → ℝ, X c = ∑ i : Fin m, c i • z i.castSucc := by
    intro c; simp [X, LinearMap.sum_apply]
  have hY : ∀ c : Fin m → ℝ, Y c = ∑ i : Fin m, c i • z i.succ := by
    intro c; simp [Y, LinearMap.sum_apply]
  have hYA : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → ∀ c, Y c = A (X c) := by
    intro A hA c
    rw [hX, hY, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hA]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA⟩ c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [hYA A hA, hc, map_zero]
  · intro h
    obtain ⟨A, hA⟩ := exists_factor X Y h
    refine ⟨A, fun i => ?_⟩
    have h1 := hA (Pi.single i 1)
    rw [hX, hY] at h1
    simpa [Pi.single_apply] using h1
  · intro A P G hA hXG hPP hcontr
    have hYG : Y.comp G = A.comp P := by
      ext u : 1
      rw [LinearMap.comp_apply, hYA A hA, LinearMap.comp_apply, ← hXG, LinearMap.comp_apply]
    refine ⟨hYG, fun ε hε => ⟨?_, ?_⟩⟩
    · intro h u hu
      rw [LinearMap.mem_ker] at hu
      have := h u
      rw [hYG, LinearMap.comp_apply, hu, map_zero, sub_zero] at this
      exact this
    · intro h u
      have hmem : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have : P (P u) = P u := by
          have := congrArg (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) => T u) hPP
          simpa using this
        rw [this, sub_self]
      have h1 := h (u - P u) hmem
      rw [hYG, LinearMap.comp_apply, ← map_sub]
      exact h1.trans (mul_le_mul_of_nonneg_left (hcontr u) hε)
