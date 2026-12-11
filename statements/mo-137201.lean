import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Adding morphisms to a category without changing homotopy type

Source: https://mathoverflow.net/questions/137201
-/

namespace OMA.S_mo_137201

open CategoryTheory

universe u

/-- A small category is tame in the sense of the problem if each hom-set has at most one
element and, for distinct objects `x` and `y`, if `x ⟶ y` is nonempty then `y ⟶ x` is empty. -/
def IsTameCategory (C : Type u) [CategoryTheory.SmallCategory C] : Prop :=
  (∀ x y : C, Subsingleton (x ⟶ y)) ∧
    ∀ ⦃x y : C⦄, x ≠ y → Nonempty (x ⟶ y) → IsEmpty (y ⟶ x)

/-- The disjoint union `⨆_{x, y ∈ C₀} C(x, y)` of all hom-sets of `C`. -/
abbrev Morphism (C : Type u) [CategoryTheory.SmallCategory C] : Type u :=
  Σ x y : C, x ⟶ y

/-- Generating arrows of the enhanced category `C[μ]`: all morphisms of `C` together with a
formal reverse arrow `g : y ⟶ x` for every morphism `f : x ⟶ y` belonging to `μ`. -/
inductive EnhancedGen (C : Type u) [CategoryTheory.SmallCategory C]
    (μ : Set (Morphism C)) : C → C → Type u
  | base {x y : C} (f : x ⟶ y) : EnhancedGen C μ x y
  | inv {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) : EnhancedGen C μ y x

/-- The underlying vertex type of the generating quiver for `C[μ]`. -/
def EnhancedQuiver (C : Type u) [CategoryTheory.SmallCategory C]
    (_ : Set (Morphism C)) : Type u := C

instance instQuiverEnhancedQuiver (C : Type u) [CategoryTheory.SmallCategory C]
    (μ : Set (Morphism C)) : Quiver (EnhancedQuiver C μ) where
  Hom := EnhancedGen C μ

/-- Defining relations of the enhanced category `C[μ]`: identities and composition of `C`,
together with `f ≫ g ≫ f = f` and `g ≫ f ≫ g = g` for each `f : x ⟶ y` in `μ` and its added
morphism `g : y ⟶ x`. -/
inductive EnhancedRel (C : Type u) [CategoryTheory.SmallCategory C]
    (μ : Set (Morphism C)) : HomRel (CategoryTheory.Paths (EnhancedQuiver C μ))
  | base_id (x : C) :
      EnhancedRel C μ
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base (𝟙 x)))
        (𝟙 ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).obj x))
  | base_comp : ∀ {x y z : C} (f : x ⟶ y) (f' : y ⟶ z),
      EnhancedRel C μ
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base (f ≫ f')))
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f) ≫
          (CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f'))
  | fgf : ∀ {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ),
      EnhancedRel C μ
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f) ≫
          (CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf) ≫
          (CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f))
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f))
  | gfg : ∀ {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ),
      EnhancedRel C μ
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf) ≫
          (CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f) ≫
          (CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf))
        ((CategoryTheory.Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf))

/-- The `g`-enhanced category `C[μ]`. -/
abbrev Enhanced (C : Type u) [CategoryTheory.SmallCategory C]
    (μ : Set (Morphism C)) : Type u :=
  CategoryTheory.Quotient (EnhancedRel C μ)

/-- A set `μ` of morphisms of `C` is zig-zag acyclic if `C` admits no zig-zag cycle
`x₀ → y₀ ← x₁ → y₁ ← ⋯ ← xₖ → yₖ ← x₀` with all `xⱼ` and `yⱼ` pairwise distinct, all forward
morphisms `xⱼ → yⱼ` in `μ`, and all backward morphisms `xⱼ₊₁ → yⱼ` not in `μ`. -/
def IsZigZagAcyclic (C : Type u) [CategoryTheory.SmallCategory C]
    (μ : Set (Morphism C)) : Prop :=
  ¬ ∃ (k : ℕ) (x y : Fin (k + 1) → C)
      (fwd : ∀ j : Fin (k + 1), x j ⟶ y j)
      (bwd : ∀ j : Fin (k + 1), x (j + 1) ⟶ y j),
      Function.Injective (Sum.elim x y) ∧
      (∀ j : Fin (k + 1), (⟨x j, y j, fwd j⟩ : Morphism C) ∈ μ) ∧
      (∀ j : Fin (k + 1), (⟨x (j + 1), y j, bwd j⟩ : Morphism C) ∉ μ)

/-- The classifying space `BD` of a small category `D`, defined as the geometric realization
of its nerve. -/
noncomputable abbrev classifyingSpace
    (D : Type u) [CategoryTheory.SmallCategory D] : TopCat.{u} :=
  SSet.toTop.obj (CategoryTheory.nerve D)

theorem main :
    ∀ (C : Type u) [CategoryTheory.SmallCategory C] [Finite C],
      IsTameCategory C →
      ∀ (μ : Set (Morphism C)),
        IsZigZagAcyclic C μ →
        Nonempty (ContinuousMap.HomotopyEquiv
          (classifyingSpace (Enhanced C μ)) (classifyingSpace C)) := by
  sorry

end OMA.S_mo_137201
