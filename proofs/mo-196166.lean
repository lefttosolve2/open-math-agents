import OMAStatements.S_mo_196166

open OMA.S_mo_196166

theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcov
  constructor
  · intro hclosed i j
    exact hclosed.preimage continuous_subtype_val
  · intro hloc
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ hxy
    have hx : x ∈ ⋃ i, U i := hcov.symm ▸ Set.mem_univ x
    have hy : y ∈ ⋃ j, U j := hcov.symm ▸ Set.mem_univ y
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
    have hcl := hloc i j
    rw [isClosed_induced_iff] at hcl
    rcases hcl with ⟨F, hFclosed, hFeq⟩
    refine ⟨Fᶜ ∩ (U i ×ˢ U j), ?_, hFclosed.isOpen_compl.inter ((hU i).prod (hU j)), ?_⟩
    · rintro ⟨a, b⟩ ⟨habF, habU⟩
      intro hdiag
      have hmem : (⟨(a, b), habU⟩ : (U i ×ˢ U j)) ∈ ((↑) : (U i ×ˢ U j) → X × X) ⁻¹' Set.diagonal X :=
        hdiag
      rw [← hFeq] at hmem
      exact habF hmem
    · refine ⟨?_, hxi, hyj⟩
      intro hFxy
      have hmem : (⟨(x, y), ⟨hxi, hyj⟩⟩ : (U i ×ˢ U j)) ∈ ((↑) : (U i ×ˢ U j) → X × X) ⁻¹' F :=
        hFxy
      rw [hFeq] at hmem
      exact hxy hmem
