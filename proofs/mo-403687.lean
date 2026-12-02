import OMAStatements.S_mo_403687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton K V x hx).symm
      ≪≫ₗ LinearEquiv.toSpanNonzeroSingleton K V y hy)
  refine ⟨g, ?_⟩
  have h1 := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  have h2 : (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm
      ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (LinearEquiv.toSpanNonzeroSingleton_one K V x hx).symm
  rw [LinearEquiv.trans_apply, h2, LinearEquiv.toSpanNonzeroSingleton_one] at h1
  exact h1.symm
