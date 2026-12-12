import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

/-! # Symmetric, antisymmetric, and complementary S_3-invariant projections
Source: https://mathoverflow.net/questions/89001 (question body)

Let `k` be a field with `(6 : k) ≠ 0` and let `W` be a `k`-vector space carrying a
`k`-linear action of `S₃ = Equiv.Perm (Fin 3)` (for instance `V^{⊗ 3}`). Define the
symmetrizer `symProj`, antisymmetrizer `altProj`, and complementary projection
`compProj w = w - symProj w - altProj w`. Then `symProj`, `altProj`, and `compProj`
are pairwise orthogonal idempotent `S₃`-equivariant projections summing to the
identity, decomposing `W` into symmetric, antisymmetric, and complementary
`S₃`-invariant subspaces.

Credit: @yhay81

This formalizes the remark in the question body about decomposing `V^{⊗ 3}` into
symmetric tensors, antisymmetric tensors, and a complement; it does not address the
question's main problem of finding algebraic relations (plethysms) between general
Schur functors.
-/

namespace OMA.S_mo_89001

def symProj (k W : Type) [Field k] [AddCommGroup W] [Module k W]
    [DistribMulAction (Equiv.Perm (Fin 3)) W] (w : W) : W :=
  (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), σ • w

def altProj (k W : Type) [Field k] [AddCommGroup W] [Module k W]
    [DistribMulAction (Equiv.Perm (Fin 3)) W] (w : W) : W :=
  (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • (σ • w)

def compProj (k W : Type) [Field k] [AddCommGroup W] [Module k W]
    [DistribMulAction (Equiv.Perm (Fin 3)) W] (w : W) : W :=
  w - symProj k W w - altProj k W w

theorem main :
    ∀ (k W : Type) [Field k] [AddCommGroup W] [Module k W]
      [DistribMulAction (Equiv.Perm (Fin 3)) W]
      [SMulCommClass k (Equiv.Perm (Fin 3)) W],
      (6 : k) ≠ 0 →
      (∀ w : W, symProj k W w + altProj k W w + compProj k W w = w) ∧
      (∀ w : W, symProj k W (symProj k W w) = symProj k W w) ∧
      (∀ w : W, altProj k W (altProj k W w) = altProj k W w) ∧
      (∀ w : W, compProj k W (compProj k W w) = compProj k W w) ∧
      (∀ w : W, symProj k W (altProj k W w) = 0 ∧ altProj k W (symProj k W w) = 0) ∧
      (∀ w : W, symProj k W (compProj k W w) = 0 ∧ compProj k W (symProj k W w) = 0) ∧
      (∀ w : W, altProj k W (compProj k W w) = 0 ∧ compProj k W (altProj k W w) = 0) ∧
      (∀ (σ : Equiv.Perm (Fin 3)) (w : W),
        σ • symProj k W w = symProj k W w ∧
        σ • altProj k W w = ((Equiv.Perm.sign σ : ℤ) : k) • altProj k W w ∧
        σ • compProj k W w = compProj k W (σ • w)) := by
  sorry

end OMA.S_mo_89001
