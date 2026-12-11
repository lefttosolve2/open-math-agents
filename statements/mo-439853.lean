import Mathlib

/-!
# Geometric generic point of a complete linear system

Source: https://mathoverflow.net/questions/439853
Credit: @tygyh

This file formalizes the first question only, using base change of the universal
hyperplane-section family to the geometric generic point. Do not prove it here:
the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_439853

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- We interpret the first question as asking whether the universal hyperplane-section
family remains a closed subscheme after base change to the geometric generic point.
Here `family` is the incidence subscheme of `S × Σ`, and `ηbar` is the map from the
geometric generic point to `Σ`. The resulting immersion has target `S` base-changed
to that point, not the original `S`. The separate cohomology question is not included.
Source: https://mathoverflow.net/questions/439853 -/
theorem main :
    ∀ {S B C G : Scheme} (family : C ⟶ S ⨯ B) [IsClosedImmersion family]
      (ηbar : G ⟶ B),
      IsClosedImmersion (Limits.pullback.fst (Limits.prod.map (𝟙 S) ηbar) family) := by
  sorry

end OMA.S_mo_439853

