import OMAStatements.S_arxiv_2204_10924

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · intro hI
    let J : (Submodule R A)ˣ :=
      Units.map (FractionalIdeal.coeSubmoduleHom R⁰ A).toMonoidHom hI.unit
    have hker : J ∈ (Submodule.unitsToPic R A).ker := Subsingleton.elim _ _
    rw [Submodule.ker_unitsToPic] at hker
    obtain ⟨a, ha⟩ := hker
    refine ⟨a, FractionalIdeal.coeToSubmodule_injective ?_⟩
    change (I : Submodule R A) = ((FractionalIdeal.spanSingleton R⁰ (a : A)) : Submodule R A)
    rw [FractionalIdeal.coe_spanSingleton]
    have hv := congrArg (fun u : (Submodule R A)ˣ => (u : Submodule R A)) ha
    change Submodule.span R {(a : A)} = ((hI.unit : FractionalIdeal R⁰ A) : Submodule R A) at hv
    rw [hI.unit_spec] at hv
    exact hv.symm
  · rintro ⟨a, rfl⟩
    refine ⟨⟨_, FractionalIdeal.spanSingleton R⁰ (↑a⁻¹ : A), ?_, ?_⟩, rfl⟩ <;> simp
