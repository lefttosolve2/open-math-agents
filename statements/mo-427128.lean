import Mathlib

/-!
# Do topoi have injective hulls?

Source: https://mathoverflow.net/questions/427128

Formalizes Question 2 (the title question) of MathOverflow 427128 for Grothendieck topoi:
does every Grothendieck topos `X` admit an essential embedding `f : X → I` into an injective
Grothendieck topos `I`?

Conventions:
* A Grothendieck topos is presented by a small site `(C, J)` (in `Type 0`) via its category of
  sheaves `Sheaf J Type`.
* A geometric morphism `f : X → Y` consists of an inverse image functor `f.inv : Y ⥤ X`, a direct
  image functor `f.dir : X ⥤ Y`, an adjunction `f.inv ⊣ f.dir`, and finite-limit preservation of
  `f.inv`.
* An embedding is a geometric morphism whose direct image functor `f.dir` is full and faithful.
* An embedding `f : X → Y` is essential (in the sense of injective-hull theory, unrelated to
  essential geometric morphisms) if for every Grothendieck topos `Z` and every geometric morphism
  `g : Y → Z`, `g` is an embedding if and only if `g ∘ f` is an embedding.
* A Grothendieck topos `I` is injective (with respect to embeddings) if every geometric morphism
  `u : A → I` extends along every embedding `e : A → B` of Grothendieck topoi up to natural
  isomorphism of inverse image functors.
-/

namespace OMA.S_mo_427128

open CategoryTheory

/-- A small site `(C, J)` presenting a Grothendieck topos `Sheaf J Type`. -/
structure Site where
  C : Type
  [instCategory : SmallCategory C]
  J : GrothendieckTopology C

instance (s : Site) : SmallCategory s.C := s.instCategory

/-- The Grothendieck topos of `Type`-valued sheaves on a small site. -/
abbrev ToposCat (s : Site) : Type 1 :=
  Sheaf s.J Type

/-- A geometric morphism `f : E → F` between categories (specifically Grothendieck topoi). -/
structure GeomMor (E F : Type 1) [Category.{0} E] [Category.{0} F] where
  inv : F ⥤ E
  dir : E ⥤ F
  adj : inv ⊣ dir
  preservesFiniteLimits : Limits.PreservesFiniteLimits inv

/-- Composition of geometric morphisms `g ∘ f : E → G`. -/
def GeomMor.comp {E F G : Type 1} [Category.{0} E] [Category.{0} F] [Category.{0} G]
    (g : GeomMor F G) (f : GeomMor E F) : GeomMor E G where
  inv := g.inv ⋙ f.inv
  dir := f.dir ⋙ g.dir
  adj := g.adj.comp f.adj
  preservesFiniteLimits :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ g.inv f.inv
      g.preservesFiniteLimits f.preservesFiniteLimits

/-- A geometric morphism is an embedding if its direct image functor is full and faithful. -/
def IsEmbedding {E F : Type 1} [Category.{0} E] [Category.{0} F] (f : GeomMor E F) : Prop :=
  f.dir.Full ∧ f.dir.Faithful

/-- An embedding `f : X → Y` of Grothendieck topoi is essential if for every geometric morphism
`g : Y → Z`, `g` is an embedding if and only if `g ∘ f` is an embedding. -/
def IsEssentialEmbedding {x y : Site} (f : GeomMor (ToposCat x) (ToposCat y)) : Prop :=
  IsEmbedding f ∧
    ∀ (z : Site) (g : GeomMor (ToposCat y) (ToposCat z)),
      IsEmbedding g ↔ IsEmbedding (g.comp f)

/-- A Grothendieck topos `I` is injective with respect to embeddings if every geometric morphism
`u : A → I` extends along every embedding `e : A → B` of Grothendieck topoi up to natural
isomorphism. -/
def IsInjective (i : Site) : Prop :=
  ∀ (a b : Site) (e : GeomMor (ToposCat a) (ToposCat b)),
    IsEmbedding e →
    ∀ (u : GeomMor (ToposCat a) (ToposCat i)),
      ∃ (v : GeomMor (ToposCat b) (ToposCat i)),
        Nonempty ((v.comp e).inv ≅ u.inv)

/-- Question 2 of MathOverflow 427128: every Grothendieck topos admits an essential embedding into
an injective Grothendieck topos (an injective hull). -/
theorem main :
    ∀ x : Site, ∃ (i : Site) (f : GeomMor (ToposCat x) (ToposCat i)),
      IsInjective i ∧ IsEssentialEmbedding f := by
  sorry

end OMA.S_mo_427128
