import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# A sheaf between two line bundles need not be locally free on a regular surface

Source: https://mathoverflow.net/questions/418300
Counterexample: https://mathoverflow.net/a/418305

On an affine scheme, the two line bundles are represented by invertible
modules. The free locus of the intervening finite module records where its
associated sheaf is locally free. The affine-plane example refutes the
unconditional implication asked about in the source.
-/

namespace OMA.S_mo_418300

theorem main : ¬ (∀ (R : Type) [CommRing R] [IsRegularRing R],
    ringKrullDim R = 2 →
    ∀ (L₁ F L₂ : Type) [AddCommGroup L₁] [AddCommGroup F] [AddCommGroup L₂]
      [Module R L₁] [Module R F] [Module R L₂]
      [Module.Invertible R L₁] [Module.Finite R F] [Module.Invertible R L₂]
      (i : L₁ →ₗ[R] F) (j : F →ₗ[R] L₂),
      Function.Injective i → Function.Injective j → Module.freeLocus R F = Set.univ) := by
  sorry

end OMA.S_mo_418300
