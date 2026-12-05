import OMAStatements.S_mo_217873

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y _ I r hr _ hsep hfin
  let φ : X → (I → Y) := fun x i => r i x
  have hcont : Continuous φ := continuous_pi hr
  have hinj : Function.Injective φ := fun x z h => hsep x z (congrFun h)
  have hclosed : IsClosed (Set.range φ) := (isCompact_range hcont).isClosed
  have hsurj : Function.Surjective φ := by
    intro v
    have hv : v ∈ closure (Set.range φ) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi'] at hU
      obtain ⟨s, t, ht, hst⟩ := hU
      obtain ⟨x, hx⟩ := hfin s v
      refine ⟨φ x, hst ?_, ⟨x, rfl⟩⟩
      intro i hi
      rw [show φ x i = v i from hx i hi]
      exact mem_of_mem_nhds (ht i)
    rwa [hclosed.closure_eq] at hv
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)⟩
