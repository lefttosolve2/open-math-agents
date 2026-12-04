import Mathlib

/-!
# Avoiding Cartan subalgebra in a Lie algebra

Source: https://mathoverflow.net/questions/481910
Credit: @bufoproover

Let G be a simple complex algebraic group acting on its Lie algebra 𝔤 by the
adjoint representation. Find the largest integer d such that every complex
linear subspace U of 𝔤 with dimension at most d meets some Cartan subalgebra
of 𝔤 only in zero. The Cartan subalgebra may depend on U. The conjectured
value is the codimension of a Cartan subalgebra, namely dim 𝔤 minus rank 𝔤.

The condition depends only on 𝔤, so the statement ranges over finite-dimensional
simple complex Lie algebras. A Cartan subalgebra is a nilpotent, self-normalizing
Lie subalgebra, and the intersection is taken in the lattice of complex vector
subspaces. The maximum is over all integers: the proposed value must itself
satisfy the condition, and no larger integer may satisfy it.

The source singles out G = SLₙ(ℂ), for n ≥ 2 in the simple setting, acting by
conjugation on the trace-zero matrices 𝔰𝔩ₙ(ℂ). With matrix indices `Fin n`,
this is the case `LieAlgebra.SpecialLinear.sl (Fin n) ℂ`, and the proposed
maximum is n² − n.
-/

namespace OMA.S_mo_481910

theorem main :
    ∀ (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
      [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤],
      IsGreatest
        {d : ℤ | ∀ U : Submodule ℂ 𝔤, (Module.finrank ℂ U : ℤ) ≤ d →
          ∃ 𝔱 : LieSubalgebra ℂ 𝔤, 𝔱.IsCartanSubalgebra ∧ U ⊓ 𝔱.toSubmodule = ⊥}
        ((Module.finrank ℂ 𝔤 : ℤ) - (LieAlgebra.rank ℂ 𝔤 : ℤ)) := by
  sorry

end OMA.S_mo_481910
