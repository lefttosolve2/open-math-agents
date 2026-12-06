import Mathlib

/-!
# Simple Lie algebras as Levi factors of derivation algebras of 2-step nilpotent Lie algebras

Source: https://mathoverflow.net/questions/514746

**Question.** For every finite-dimensional simple complex Lie algebra `𝔤`, is there some 2-step
nilpotent complex Lie algebra `𝔥` such that `𝔤` is isomorphic to a Levi subalgebra of
`Der_ℂ(𝔥)`?

`main` states yes. A disproof is a finite-dimensional simple complex Lie algebra that is not
isomorphic to a Levi subalgebra of the derivation algebra of any finite-dimensional 2-step nilpotent
complex Lie algebra. The comments of the post record the case `𝔤 = 𝔰𝔭(n, ℂ)`, realized with the
Heisenberg Lie algebra. Flanigan (Pacific J. Math. 57 (1975)) realizes the classical simple Lie
algebras as Levi factors of derivation algebras of nilpotent Lie algebras, without the 2-step
condition.

Formalization. `𝔥` is required to be finite-dimensional, so that `Der_ℂ(𝔥)`, Mathlib's
`LieDerivation ℂ 𝔥 𝔥` with the commutator bracket, is a finite-dimensional Lie algebra with a
Levi decomposition. A Lie algebra is 2-step nilpotent when it has nilpotency class exactly `2`:
all brackets `[x, [y, z]]` vanish but some bracket `[x, y]` does not. A Levi subalgebra of a
finite-dimensional Lie algebra `D` is a Lie subalgebra that is a vector space complement of the
radical (Mathlib's `LieAlgebra.radical`, the largest solvable ideal); by Levi's theorem it exists
and is isomorphic to the semisimple quotient of `D` by its radical.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_514746

def IsTwoStepNilpotent (L : Type) [LieRing L] : Prop :=
  (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0

def IsLeviSubalgebra (D : Type) [LieRing D] [LieAlgebra ℂ D] (s : LieSubalgebra ℂ D) : Prop :=
  IsCompl s.toSubmodule (LieAlgebra.radical ℂ D).toSubmodule

theorem main : ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g],
    LieAlgebra.IsSimple ℂ g →
      ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℂ h) (_ : FiniteDimensional ℂ h),
        IsTwoStepNilpotent h ∧
          ∃ s : LieSubalgebra ℂ (LieDerivation ℂ h h),
            IsLeviSubalgebra (LieDerivation ℂ h h) s ∧ Nonempty (g ≃ₗ⁅ℂ⁆ s) := by
  sorry

end OMA.S_mo_514746
