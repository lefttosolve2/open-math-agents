import OMAStatements.S_mo_420681

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hm hd hu
  classical
  let f : (Σ i, s i) → ℝ := fun a => a.2
  have hinj : Function.Injective f := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    change x = y at h
    subst y
    have e : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) hx hy
    subst j
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ ⋃ i, s i := by rw [hu]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, x, hi⟩, rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hmeas : Measurable f := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    exact measurable_subtype_coe hA
  have hi : Measurable e.symm := by
    intro A hA
    have hA' (i : ℕ) : MeasurableSet ((@Sigma.mk ℕ (fun j => ↥(s j)) i) ⁻¹' A) :=
      MeasurableSpace.measurableSet_iInf.mp hA i
    have he : e.symm ⁻¹' A = ⋃ i, Subtype.val '' ((@Sigma.mk ℕ (fun j => ↥(s j)) i) ⁻¹' A) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · intro h
        cases h_1 : e.symm x with
        | mk i y =>
          have hy : f ⟨i, y⟩ = x := by
            change e ⟨i,y⟩ = x
            simpa only [h_1] using e.apply_symm_apply x
          rw [h_1] at h
          exact ⟨i, y, h, hy⟩
      · rintro ⟨i, y, hy, rfl⟩
        change e.symm (e ⟨i,y⟩) ∈ A
        simpa only [Equiv.symm_apply_apply] using hy
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      (MeasurableEmbedding.subtype_coe (hm i)).measurableSet_image.mpr (hA' i)
  refine ⟨⟨e, hmeas, hi⟩, ?_⟩
  change Continuous f
  rw [continuous_sigma_iff]
  intro i
  exact continuous_subtype_val
