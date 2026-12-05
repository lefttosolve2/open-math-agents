import OMAStatements.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  let J := IsLocalRing.maximalIdeal R ^ N
  let f : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    (Submodule.factor (M := R) inf_le_left).prod (Submodule.factor inf_le_right)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x
    refine Quotient.inductionOn x ?_
    intro r hr
    simp only [LinearMap.mem_ker, LinearMap.prod_apply] at hr
    have e := Prod.mk_eq_zero.mp hr
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(Submodule.Quotient.mk_eq_zero _).mp e.1,
      (Submodule.Quotient.mk_eq_zero _).mp e.2⟩
  exact (Module.length_le_of_injective f hf).trans_eq (Module.length_prod R (R ⧸ I) (R ⧸ J))
