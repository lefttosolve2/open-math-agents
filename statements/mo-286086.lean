import Mathlib

/-!
# (Middling) good morphisms of triangles

Source: https://mathoverflow.net/questions/286086
Credit: @SirMacke

The source asks several questions. The first two (how to check in practice that a morphism is
middling good; what middling good morphisms are in the derived category of vector spaces) are
open-ended and are not formalized. This file states the last one:

"In a derived category, suppose we are interested in completing a morphism of distinguished
triangles to a 3 × 3 diagram

    X   → Y   → Z   → X[1]
    ↓     ↓     ↓     ↓
    X'  → Y'  → Z'  → X'[1]
    ↓     ↓     ↓     ↓
    X'' → Y'' → Z'' → X''[1]
    ↓     ↓     ↓     ↓
    X[1]→ Y[1]→ Z[1]→ X[2]

where the columns are distinguished and the third row is not necessarily distinguished, but at
least induces a long exact sequence in cohomology
`⋯ → Hⁱ(X'') → Hⁱ(Y'') → Hⁱ(Z'') → Hⁱ⁺¹(X'') → ⋯`. Is it always possible to do that?"

Formalization choices:
* "A derived category" is the derived category `DerivedCategory C` of an abelian category `C`,
  and `Hⁱ` is `DerivedCategory.homologyFunctor C i`.
* The given morphism of distinguished triangles `φ : T ⟶ T'` (first two rows) includes its
  third component `Z ⟶ Z'`, which is kept.
* The 3 × 3 diagram follows the convention the source recalls for middling good morphisms
  (Neeman; Stacks Project, Tag 05R0): every square commutes except the bottom right one, which
  anticommutes. The last row is the first row shifted, with maps `u[1]`, `v[1]`, `w[1]`, and the
  last column is the shift of the first one. The squares between the second and third rows
  (including the last column) say that `ψ : T' ⟶ T''` is a morphism of triangles.
  `X[2]` is written `X⟦1⟧⟦1⟧`.
* The third row `T''` is any triangle. "Induces a long exact sequence in cohomology" means the
  sequence `Hⁿ(X'') → Hⁿ(Y'') → Hⁿ(Z'') → Hⁿ⁺¹(X'') → Hⁿ⁺¹(Y'')` is exact at every interior
  term. The connecting map `Hⁿ(Z'') → Hⁿ⁺¹(X'')` is the one induced by `Z'' → X''[1]`
  (`DerivedCategory.HomologySequence.δ`).
-/

universe w v u

namespace OMA.S_mo_286086

open CategoryTheory Category Limits Pretriangulated DerivedCategory

/-- MathOverflow 286086 (last question): every morphism of distinguished triangles in a derived
category can be completed to a 3 × 3 diagram with distinguished columns whose third row induces
a long exact sequence in cohomology. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
      (T T' : Triangle (DerivedCategory C)), T ∈ distTriang _ → T' ∈ distTriang _ →
      ∀ φ : T ⟶ T',
      ∃ (T'' : Triangle (DerivedCategory C)) (ψ : T' ⟶ T'')
        (b₁ : T''.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) (b₂ : T''.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧)
        (b₃ : T''.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧),
        -- the three columns are distinguished
        Triangle.mk φ.hom₁ ψ.hom₁ b₁ ∈ distTriang _ ∧
        Triangle.mk φ.hom₂ ψ.hom₂ b₂ ∈ distTriang _ ∧
        Triangle.mk φ.hom₃ ψ.hom₃ b₃ ∈ distTriang _ ∧
        -- the squares between the third and the fourth row
        T''.mor₁ ≫ b₂ = b₁ ≫ T.mor₁⟦(1 : ℤ)⟧' ∧
        T''.mor₂ ≫ b₃ = b₂ ≫ T.mor₂⟦(1 : ℤ)⟧' ∧
        -- the bottom right square anticommutes
        T''.mor₃ ≫ b₁⟦(1 : ℤ)⟧' = -(b₃ ≫ T.mor₃⟦(1 : ℤ)⟧') ∧
        -- the third row induces a long exact sequence in cohomology
        ∀ (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁),
          (∃ h, (ShortComplex.mk ((homologyFunctor C n₀).map T''.mor₁)
            ((homologyFunctor C n₀).map T''.mor₂) h).Exact) ∧
          (∃ h, (ShortComplex.mk ((homologyFunctor C n₀).map T''.mor₂)
            (HomologySequence.δ T'' n₀ n₁ hn) h).Exact) ∧
          (∃ h, (ShortComplex.mk (HomologySequence.δ T'' n₀ n₁ hn)
            ((homologyFunctor C n₁).map T''.mor₁) h).Exact) := by
  sorry

end OMA.S_mo_286086
