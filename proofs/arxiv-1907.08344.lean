import OMAStatements.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  set J := IsLocalRing.maximalIdeal R ^ N
  let f : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    LinearMap.prod (Submodule.factor (inf_le_left : I ⊓ J ≤ I))
      (Submodule.factor (inf_le_right : I ⊓ J ≤ J))
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker] at hx
    simp only [f, LinearMap.prod_apply, Function.prod, Submodule.factor_mk, Prod.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have h1 : (Submodule.Quotient.mk r : R ⧸ I) = 0 := hx.1
    have h2 : (Submodule.Quotient.mk r : R ⧸ J) = 0 := hx.2
    exact ⟨(Submodule.Quotient.mk_eq_zero _).1 h1, (Submodule.Quotient.mk_eq_zero _).1 h2⟩
  have h := Module.length_le_of_injective f hf
  rw [Module.length_prod] at h
  exact h
