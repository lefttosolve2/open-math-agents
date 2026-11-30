import Mathlib

/-!
# A module sandwiched between line bundles on a regular surface

MathOverflow question 418300, https://mathoverflow.net/questions/418300.
The unconditional local-freeness claim is expressed on affine schemes. Invertible
modules represent the two line bundles, and the free locus tests local freeness
of the finite module between them.
-/

namespace OMA.S_mo_418300

theorem main : ∀ (R : Type) [CommRing R] [IsRegularRing R]
    (hDim : ringKrullDim R = 2)
    (L₁ F L₂ : Type) [AddCommGroup L₁] [AddCommGroup F] [AddCommGroup L₂]
    [Module R L₁] [Module R F] [Module R L₂]
    [Module.Invertible R L₁] [Module.Finite R F] [Module.Invertible R L₂]
    (i : L₁ →ₗ[R] F) (j : F →ₗ[R] L₂)
    (_ : Function.Injective i) (_ : Function.Injective j),
    Module.freeLocus R F = Set.univ := by
  sorry

end OMA.S_mo_418300
