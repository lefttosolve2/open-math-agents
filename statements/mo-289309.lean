import Mathlib

/-!
Source: https://mathoverflow.net/questions/289309

Question (1) asks whether the double dual of the simple module of a
non-selfinjective local Artin algebra can be indecomposable. We ask for a
finite-dimensional example over a field. The first dual is a right module,
with pointwise right multiplication, and the second is a left module.
Question (2) is a further request for a general description.
-/

namespace OMA.S_mo_289309

abbrev DD (A S : Type) [Ring A] [AddCommGroup S] [Module A S] :=
  (S →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A

theorem main : ∃ (k A S : Type) (_ : Field k) (_ : Ring A) (_ : Algebra k A)
    (_ : FiniteDimensional k A) (_ : IsLocalRing A)
    (_ : AddCommGroup S) (_ : Module A S),
    ¬ Module.Injective A A ∧ IsSimpleModule A S ∧ Nontrivial (DD A S) ∧
    ∀ P Q : Submodule A (DD A S), IsCompl P Q → P = ⊥ ∨ Q = ⊥ := by
  sorry

end OMA.S_mo_289309
