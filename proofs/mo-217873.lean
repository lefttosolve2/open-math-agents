import OMAStatements.S_mo_217873

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y hY I r hr hfix hinj hfin
  have hcont : Continuous (fun (x : X) (i : I) => r i x) := continuous_pi hr
  have hinj' : Function.Injective (fun (x : X) (i : I) => r i x) := by
    intro x z h
    exact hinj x z (fun i => congrFun h i)
  have hsurj : Function.Surjective (fun (x : X) (i : I) => r i x) := by
    intro v
    have hclosed : ∀ i, IsClosed {x : X | r i x = v i} := fun i =>
      isClosed_eq (hr i) continuous_const
    have h := IsCompact.inter_iInter_nonempty (isCompact_univ (X := X))
      (fun i => {x : X | r i x = v i}) hclosed (by
        intro s
        obtain ⟨x, hx⟩ := hfin s v
        refine ⟨x, Set.mem_univ x, ?_⟩
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact hx)
    obtain ⟨x, -, hx⟩ := h
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx
    exact ⟨x, funext hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj', hsurj⟩) hcont⟩
