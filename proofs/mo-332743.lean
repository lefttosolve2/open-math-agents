import OMAStatements.S_mo_332743
import Mathlib

/-!
The Grothendieck and enough-projectives properties are Mathlib instances. Every module is the
supremum of its cyclic submodules, which are finitely generated. The free module on countably many
generators is not a quotient of a finitely generated module: it would be finite, so its basis
indexed by the natural numbers would be finite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332743.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro M
    refine eq_top_iff.mpr fun x _ => ?_
    exact (le_sSup (show Submodule.span ℤ {x} ∈ {N : Submodule ℤ M | N.FG} from
      Submodule.fg_span_singleton x)) (Submodule.mem_span_singleton_self x)
  · refine ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), fun P hP _ f hf => ?_⟩
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hf
    have hfin : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.of_surjective f.hom hsurj
    have hinf : _root_.Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ))
    exact not_finite ℕ
