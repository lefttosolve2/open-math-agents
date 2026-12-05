import OMAStatements.S_mo_420681

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hunion
  let f : (Σ i, s i) → ℝ := fun p => p.2.1
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      rcases p with ⟨i, x, hx⟩
      rcases q with ⟨j, y, hy⟩
      dsimp only [f] at hpq
      subst hpq
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hx hy
      subst hij
      rfl
    · intro x
      have hx : x ∈ ⋃ i, s i := by
        rw [hunion]
        exact Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  let e0 : (Σ i, s i) ≃ ℝ := Equiv.ofBijective f hf_bij
  let e : (Σ i, s i) ≃ᵐ ℝ :=
    { toEquiv := e0
      measurable_toFun := by
        intro t ht
        change MeasurableSet[⨅ i, (inferInstance : MeasurableSpace (s i)).map
          (@Sigma.mk ℕ (fun k => s k) i)] (e0 ⁻¹' t)
        rw [MeasurableSpace.measurableSet_iInf]
        intro i
        exact measurable_subtype_coe ht
      measurable_invFun := by
        intro U hU
        have hU' : ∀ i, MeasurableSet ((@Sigma.mk ℕ (fun k => s k) i) ⁻¹' U) := by
          have hU'' :
              MeasurableSet[⨅ i, (inferInstance : MeasurableSpace (s i)).map
                (@Sigma.mk ℕ (fun k => s k) i)] U := hU
          exact MeasurableSpace.measurableSet_iInf.mp hU''
        have heq :
            e0.symm ⁻¹' U =
              ⋃ i : ℕ, ((↑) : s i → ℝ) '' ((@Sigma.mk ℕ (fun k => s k) i) ⁻¹' U) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
          constructor
          · intro hx
            refine ⟨(e0.symm x).1, (e0.symm x).2, ?_, ?_⟩
            · simpa using hx
            · exact e0.apply_symm_apply x
          · rintro ⟨i, y, hy, rfl⟩
            have hsymm : e0.symm y.1 = ⟨i, y⟩ := e0.symm_apply_eq.mpr rfl
            rw [hsymm]
            exact hy
        rw [heq]
        exact MeasurableSet.iUnion fun i =>
          (MeasurableEmbedding.subtype_coe (hs i)).measurableSet_image.mpr (hU' i) }
  refine ⟨e, ?_⟩
  exact continuous_sigma fun _ => continuous_subtype_val
