import OMAStatements.S_mo_420681

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  classical
  intro s hs hd hu
  let f : (Σ i, s i) → ℝ := fun z => z.2.val
  have hinj : Function.Injective f := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
    change x = y at e
    subst y
    by_cases hij : i = j
    · subst j
      rfl
    · exact (Set.disjoint_left.mp (hd hij) hx hy).elim
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ ⋃ i, s i := by simp [hu]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, x, hi⟩, rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hc : Continuous e := continuous_sigma fun _ => continuous_subtype_val
  have hfm : Measurable e := by
    intro U hU
    change @MeasurableSet _ (⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance) (e ⁻¹' U)
    exact MeasurableSpace.measurableSet_iInf.mpr (fun i =>
      (measurable_subtype_coe : Measurable (Subtype.val : s i → ℝ)) hU)
  have hsymm : Measurable e.symm := by
    have hagree (i j : ℕ) (x : ℝ) (hxi : x ∈ s i) (hxj : x ∈ s j) :
        (⟨i, x, hxi⟩ : Σ i, s i) = ⟨j, x, hxj⟩ := hinj rfl
    have hmk (i : ℕ) : Measurable (@Sigma.mk ℕ (fun j => s j) i) := by
      rw [measurable_iff_le_map]
      change (⨅ j, MeasurableSpace.map (Sigma.mk j) inferInstance) ≤
        MeasurableSpace.map (Sigma.mk i) inferInstance
      exact iInf_le _ i
    have hm := measurable_liftCover s hs (fun i x => (⟨i, x⟩ : Σ i, s i)) hmk hagree hu
    have hEq : (e.symm : ℝ → Σ i, s i) = Set.liftCover s
        (fun i x => (⟨i, x⟩ : Σ i, s i)) hagree hu := by
      funext x
      apply e.injective
      rw [e.apply_symm_apply]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, s i by simp [hu])
      rw [Set.liftCover_of_mem hi] <;> rfl
    rw [hEq]
    exact hm
  exact ⟨⟨e, hfm, hsymm⟩, hc⟩
