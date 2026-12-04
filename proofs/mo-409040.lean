import OMAStatements.S_mo_409040

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂
  have hrange : LinearMap.range A = LinearMap.ker E₂ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp [E₂, hzero x]
    · intro hy
      have hy2 : (E y).2 = 0 := by simpa [E₂] using hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, ?_⟩
      apply E.injective
      ext1
      · exact hx
      · rw [hzero x, hy2]
  refine ⟨hrange, ?_⟩
  intro v
  have hv : v = E.symm ∘ (fun i => ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ))) := rfl
  have hli0 : LinearIndependent ℝ (fun i => ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ))) := by
    have := (LinearIndependent.map' (Pi.basisFun ℝ (Fin r)).linearIndependent
      (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective))
    have heq : (fun i => ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ))) =
        (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)) ∘ (Pi.basisFun ℝ (Fin r)) := by
      funext i; simp
    rw [heq]; exact this
  refine ⟨?_, ?_⟩
  · rw [hv]
    exact hli0.map' E.symm.toLinearMap E.symm.ker
  · rw [hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [E₂, v]
    · intro y hy
      have hy2 : (E y).2 = 0 := by simpa [E₂] using hy
      have hy' : y = E.symm ((E y).1, 0) := by
        apply E.injective
        rw [LinearEquiv.apply_symm_apply]
        ext1
        · rfl
        · exact hy2
      rw [hy']
      have hmem : ((E y).1, (0 : Fin s → ℝ)) ∈ Submodule.span ℝ
          (Set.range fun i => ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ))) := by
        have : ((E y).1, (0 : Fin s → ℝ)) = ∑ i, (E y).1 i • ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ)) := by
          ext1
          · ext j
            simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · simp [Prod.snd_sum]
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have := Submodule.apply_mem_span_image_of_mem_span (f := E.symm.toLinearMap) hmem
      rw [← Set.range_comp] at this
      exact this
