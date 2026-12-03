import OMAStatements.S_arxiv_1907_08344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  let f : (R ⧸ (I ⊓ IsLocalRing.maximalIdeal R ^ N)) →ₗ[R]
      (R ⧸ I) × (R ⧸ IsLocalRing.maximalIdeal R ^ N) :=
    LinearMap.prod (Submodule.factor inf_le_left) (Submodule.factor inf_le_right)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [f, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Submodule.factor_mk,
      Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hx
    simp only [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact ⟨(Submodule.Quotient.mk_eq_zero _).1 hx.1, (Submodule.Quotient.mk_eq_zero _).1 hx.2⟩
  calc _ ≤ Module.length R ((R ⧸ I) × (R ⧸ IsLocalRing.maximalIdeal R ^ N)) :=
        Module.length_le_of_injective f hf
    _ = _ := Module.length_prod R _ _
