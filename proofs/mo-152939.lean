import OMAStatements.S_mo_152939

theorem OMA.solution : type_of% @OMA.S_mo_152939.main := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' B C
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨n, fun i => h ∘ₗ ((LinearMap.toSpanSingleton B C (π (Pi.single i 1))).restrictScalars A),
    fun i => LinearMap.proj i ∘ₗ s, ?_⟩
  ext x
  have hx : x = π (s x) := by
    have := LinearMap.congr_fun hs x
    simpa using this.symm
  have key : π (s x) = ∑ i, s x i • π (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (s x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  rw [LinearMap.sum_apply]
  conv_lhs => rw [hx, key]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
