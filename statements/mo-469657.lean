import Mathlib

/-!
# Local units in a family of S₄-extensions

Source: https://mathoverflow.net/questions/469657

For the splitting field of the quartic, injectivity of the map on units modulo
p-th powers is expressed by its trivial-kernel criterion. The local rings are
the rings of integers of the completions at all prime ideals above p.
-/

namespace OMA.S_mo_469657

open IsDedekindDomain NumberField Polynomial

/-- The quartic over the rationals with integral parameter `a`. -/
noncomputable def quartic (a : ℤ) : ℚ[X] :=
  X ^ 4 + C (a : ℚ) * X + 1

/-- The map from global units to units in the ring of integers of a completion. -/
noncomputable def localUnitMap {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) : (𝓞 L)ˣ →* (v.adicCompletionIntegers L)ˣ :=
  Units.map (algebraMap (𝓞 L) (v.adicCompletionIntegers L)).toMonoidHom

theorem main :
    ∀ (a : ℤ) (p : ℕ), Irreducible (quartic a) → p.Prime →
      4 ^ 4 - 27 * a ^ 4 = -(p : ℤ) →
      let L := (quartic a).SplittingField
      letI : NumberField L := NumberField.of_module_finite ℚ L
      ∀ u : (𝓞 L)ˣ,
        (∀ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal →
          ∃ w : (v.adicCompletionIntegers L)ˣ, w ^ p = localUnitMap v u) →
        ∃ w : (𝓞 L)ˣ, w ^ p = u := by
  sorry

end OMA.S_mo_469657
