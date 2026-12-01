import OMAStatements.S_arxiv_2204_10924

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · intro h
    let J : (Submodule R A)ˣ :=
      Units.map (FractionalIdeal.coeSubmoduleHom R⁰ A).toMonoidHom h.unit
    have hJ : J ∈ (Submodule.unitsToPic R A).ker := by
      change Submodule.unitsToPic R A J = 1
      exact Subsingleton.elim _ _
    rw [Submodule.ker_unitsToPic] at hJ
    obtain ⟨a, ha⟩ := hJ
    refine ⟨a, FractionalIdeal.coeToSubmodule_injective ?_⟩
    have he := congrArg Units.val ha
    change Submodule.span R {(a : A)} = ((h.unit : FractionalIdeal R⁰ A) : Submodule R A) at he
    rw [h.unit_spec] at he
    simpa only [FractionalIdeal.coe_spanSingleton] using he.symm
  · rintro ⟨a, rfl⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨FractionalIdeal.spanSingleton R⁰ (↑a⁻¹ : A), ?_⟩
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv, FractionalIdeal.spanSingleton_one]
