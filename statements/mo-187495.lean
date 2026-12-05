import Mathlib

/-!
# One-dimensional submodules of `𝔤 ⊗ V` for a simple Lie algebra `𝔤`

Source: https://mathoverflow.net/questions/187495
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 187495, 2014). Let `k` be an algebraically closed field of characteristic
`0` and `𝔤` a finite-dimensional semisimple Lie algebra over `k`. Whitehead's second lemma together
with `(∧²𝔤)^𝔤 ≅ H²(𝔤)` shows that `∧²𝔤` has no one-dimensional `𝔤`-submodule. The asker asks
whether this generalises. Given a finite-dimensional simple Lie algebra `𝔤` and an irreducible
`𝔤`-module `V`, can the `𝔤`-module `𝔤 ∧ V + V ∧ 𝔤`, the skew-symmetric elements of
`V ⊗ 𝔤 + 𝔤 ⊗ V`, ever contain a one-dimensional `𝔤`-submodule?

The answer notes that for `V` other than the adjoint module the sum is direct, and
`x ⊗ v - v ⊗ x ↦ x ⊗ v` identifies that module with `𝔤 ⊗ V`. Moreover `𝔤 ⊗ V ≅ Hom(V*, 𝔤)`, with
invariant elements matching module maps. So by Schur's lemma a one-dimensional submodule exists
exactly when `V ≅ 𝔤* ≅ 𝔤`. `main` states this answer: the `𝔤`-module `𝔤 ⊗ V` has a one-dimensional
Lie submodule if and only if `V` is isomorphic to the adjoint module `𝔤`. A disproof is a simple
`𝔤` and an irreducible `V` where exactly one side of the equivalence holds.

Conventions:
* `L` is the simple Lie algebra `𝔤`: `LieAlgebra.IsSimple K L` says its only ideals are `⊥` and
  `⊤` and it is not abelian. `L` acts on itself by the adjoint action.
* `V` is irreducible: `LieModule.IsIrreducible K L V` says `V` is nontrivial and its only Lie
  submodules are `⊥` and `⊤`. `V` is not required to be finite-dimensional; the answer holds
  without that assumption.
* `L ⊗[K] V` carries Mathlib's tensor product Lie module structure,
  `x • (y ⊗ v) = [x, y] ⊗ v + y ⊗ (x • v)`. A one-dimensional submodule is a Lie submodule `N`
  with `Module.finrank K N = 1`; `finrank` is `0` for infinite-dimensional `N`.
* `V ≃ₗ⁅K,L⁆ L` is an isomorphism of Lie modules. Since the Killing form of `𝔤` is non-degenerate
  and invariant, `𝔤 ≅ 𝔤*`, so this is the condition `V ≅ 𝔤*` from the answer.
-/

namespace OMA.S_mo_187495

open scoped TensorProduct

universe u v w

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L]
      (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
      [LieModule.IsIrreducible K L V],
      (∃ N : LieSubmodule K L (L ⊗[K] V), Module.finrank K N = 1) ↔
        Nonempty (V ≃ₗ⁅K,L⁆ L) := by
  sorry

end OMA.S_mo_187495
