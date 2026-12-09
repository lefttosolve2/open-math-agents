import Mathlib

/-!
# Lifting a local section to a global section along a homomorphism of quasi-coherent sheaves

Source: https://mathoverflow.net/questions/253903
Credit: @SirMacke

Question (HeinrichD): if `X` is a scheme, is it always possible to find a basis `𝓑` for the
topology of `X` such that for every quasi-coherent sheaf `M` on `X`, every `U ∈ 𝓑` and every
local section `s ∈ Γ(U, M)` there is a homomorphism `α : M → M'` into a quasi-coherent sheaf
`M'` with `α|_U` injective and `α(s) ∈ Γ(U, M')` lifting to a global section in `Γ(X, M')`?

We state the affirmative answer for every scheme. Conventions:
* a basis of the topology is a set of opens `B` with `TopologicalSpace.Opens.IsBasis B`;
* `α|_U` injective (a monomorphism of sheaves on `U`) is expressed as: `α` is injective on
  sections over every open `V ⊆ U` (for sheaves of modules this is equivalent);
* `α(s)` lifts to a global section: some `t ∈ Γ(X, M')` restricts to `α(s)` on `U`.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_253903

universe u

theorem main :
    ∀ X : Scheme.{u}, ∃ B : Set X.Opens, TopologicalSpace.Opens.IsBasis B ∧
      ∀ (M : X.Modules), M.IsQuasicoherent →
        ∀ U ∈ B, ∀ s : Γ(M, U),
          ∃ (M' : X.Modules) (_ : M'.IsQuasicoherent) (α : M ⟶ M'),
            (∀ V : X.Opens, V ≤ U → Function.Injective (α.app V)) ∧
            ∃ t : Γ(M', ⊤), M'.presheaf.map (homOfLE le_top).op t = α.app U s := by
  sorry

end OMA.S_mo_253903
