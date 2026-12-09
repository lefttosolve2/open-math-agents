import Mathlib

/-!
# Preservation of Regularity when inverting morphisms

Source: https://mathoverflow.net/questions/143277
Credit: @SirMacke

The question: starting with a regular category `C` and a class of morphisms `W` of `C`
admitting a right calculus of fractions, is the category of fractions `C[W⁻¹]` regular?

We state the positive answer. Conventions:
* regular category: Mathlib's `CategoryTheory.Regular` (finite limits, coequalizers of
  kernel pairs, regular epimorphisms stable under pullback);
* right calculus of fractions: Mathlib's `MorphismProperty.HasRightCalculusOfFractions`
  (following Gabriel–Zisman; morphisms of `C[W⁻¹]` are roofs `X ←s- X' -f→ Y` with `W s`);
* the category of fractions: Mathlib's `MorphismProperty.Localization` (`C[W⁻¹]`).
-/

namespace OMA.S_mo_143277

open CategoryTheory

universe u v

theorem main : ∀ (C : Type u) [Category.{v} C] [Regular C] (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions], Regular W.Localization := by
  sorry

end OMA.S_mo_143277
