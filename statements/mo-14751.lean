import Mathlib

/-!
# Pole of a function in a diagonal embedding of a normal affine variety

Source: https://mathoverflow.net/questions/14751

Let `X` be a normal affine algebraic variety of dimension `n` over an algebraically closed
field `k`, and let `X₁`, `X₂` be complete normal varieties over `k` containing `X` as a
Zariski dense open subset. Let `f` be a regular function on `X` such that `f` has a pole
along every irreducible component of `X₁ \ X` and of `X₂ \ X`. Let `X̄ ⊆ X₁ ×_k X₂` be the
closure of the diagonal embedding of `X` into `X₁ ×_k X₂`. Assuming that `X̄` is also normal,
is it true that `f` has a pole along every irreducible component of `X̄ \ X`?
-/

namespace OMA.S_mo_14751

open AlgebraicGeometry CategoryTheory Limits

/-- A scheme is normal if it is integral and every stalk is integrally closed. -/
def IsNormalScheme (X : Scheme) : Prop :=
  IsIntegral X ∧ ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- A normal algebraic variety over a field `k` is a normal integral scheme separated and of
finite type over `Spec k`. -/
def IsNormalVarietyOver (k : Type) [Field k] (X : Scheme)
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsNormalScheme X ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsSeparated p

/-- A complete normal algebraic variety over a field `k` is a normal integral scheme proper
over `Spec k`. -/
def IsCompleteNormalVarietyOver (k : Type) [Field k] (X : Scheme)
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsNormalScheme X ∧ IsProper p

/-- A global regular function `f` on `X` extends regularly at a point `y` of `Y` (with respect
to `i : X ⟶ Y`) if there is an open neighborhood `U` of `y` and a section `g ∈ Γ(Y, U)` pulling
back along `i` to the restriction of `f`. -/
def ExtendsRegularlyAt {X Y : Scheme} (i : X ⟶ Y) (f : Γ(X, ⊤)) (y : Y) : Prop :=
  ∃ U : Y.Opens, y ∈ U ∧ ∃ g : Γ(Y, U),
    i.app U g = X.presheaf.map (homOfLE le_top).op f

/-- A global regular function `f` on `X` has a pole along a subset `D ⊆ Y` if at a generic
point `y` of `D`, `f` does not extend regularly. -/
def HasPoleAlong {X Y : Scheme} (i : X ⟶ Y) (f : Γ(X, ⊤)) (D : Set Y) : Prop :=
  ∃ y : Y, IsGenericPoint y D ∧ ¬ ExtendsRegularlyAt i f y

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)
      (X X₁ X₂ : Scheme)
      (pX : X ⟶ Spec (CommRingCat.of k))
      (p₁ : X₁ ⟶ Spec (CommRingCat.of k))
      (p₂ : X₂ ⟶ Spec (CommRingCat.of k))
      (i₁ : X ⟶ X₁) (i₂ : X ⟶ X₂) (f : Γ(X, ⊤)),
      IsNormalVarietyOver k X pX →
      IsAffine X →
      topologicalKrullDim X = n →
      IsCompleteNormalVarietyOver k X₁ p₁ →
      IsCompleteNormalVarietyOver k X₂ p₂ →
      (hi₁ : i₁ ≫ p₁ = pX) →
      (hi₂ : i₂ ≫ p₂ = pX) →
      IsOpenImmersion i₁ →
      DenseRange i₁ →
      IsOpenImmersion i₂ →
      DenseRange i₂ →
      (∀ D ∈ irreducibleComponents ↥((Set.range i₁ : Set X₁)ᶜ),
        HasPoleAlong i₁ f (Subtype.val '' D)) →
      (∀ D ∈ irreducibleComponents ↥((Set.range i₂ : Set X₂)ᶜ),
        HasPoleAlong i₂ f (Subtype.val '' D)) →
      IsNormalScheme (pullback.lift i₁ i₂ (hi₁.trans hi₂.symm)).image →
      ∀ D ∈ irreducibleComponents
          ↥((Set.range (pullback.lift i₁ i₂ (hi₁.trans hi₂.symm)).toImage :
            Set (pullback.lift i₁ i₂ (hi₁.trans hi₂.symm)).image)ᶜ),
        HasPoleAlong (pullback.lift i₁ i₂ (hi₁.trans hi₂.symm)).toImage f
          (Subtype.val '' D) := by
  sorry

end OMA.S_mo_14751
