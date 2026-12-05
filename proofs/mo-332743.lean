import OMAStatements.S_mo_332743
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_332743.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro M
    apply top_unique
    intro x hx
    have hfg : (Submodule.span ℤ {x} : Submodule ℤ M).FG := Submodule.fg_span_singleton x
    have hle : Submodule.span ℤ {x} ≤ sSup {N : Submodule ℤ M | N.FG} := le_sSup hfg
    exact hle (Submodule.subset_span (Set.mem_singleton x))
  · refine ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), ?_⟩
    intro P hP hp f hf
    letI := hP
    have hs := (ModuleCat.epi_iff_surjective f).mp hf
    haveI : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.of_surjective f.hom hs
    haveI : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℤ (ℕ →₀ ℤ))
    exact not_finite ℕ
