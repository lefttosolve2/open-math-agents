import Mathlib

/-!
# Pole of a function in a diagonal embedding of a normal affine variety.

Source: https://mathoverflow.net/questions/14751
Credit: @SirMacke

Source: Let `X` be a normal affine algebraic variety of dimension `n` and `X̄¹`, `X̄²` complete
normal varieties containing `X` as a (Zariski) dense open subset. Let `f` be a regular function on
`X` with a pole along every irreducible component of `X̄ⁱ \ X` for `i = 1, 2`. Let
`X̄ ⊆ X̄¹ × X̄²` be the closure of the diagonal embedding of `X`. Is it true (assuming `X̄` is also
normal) that `f` has a pole along every irreducible component of `X̄ \ X`?

Conventions of this formalization.
* Varieties are over an algebraically closed field `k` (the source does not name the field):
  integral schemes, separated and of finite type over `Spec k`; complete = proper over `Spec k`.
  The dimension `n` plays no role beyond being arbitrary, so it is not mentioned.
* Normal: every local ring is integrally closed (Mathlib has no scheme-level notion).
* `X` sits in each completion through an open immersion with dense image, compatible with the
  structure morphisms.
* The closure of the diagonal is described up to isomorphism: an integral scheme `Z` with an
  open immersion `j : X → Z` of dense image and morphisms `pᵢ : Z → X̄ⁱ` with `j ≫ pᵢ = ιᵢ`, such
  that `(p₁, p₂) : Z → X̄¹ ×ₖ X̄²` is a closed immersion. Such a `Z` is exactly the closure of the
  image of the diagonal embedding with its reduced structure (it is integral, so it is the
  scheme-theoretic closure of the dense open `X`).
* An irreducible component of the (closed) boundary `Y \ X` is given by its generic point `z`:
  a point outside the image of `X` with no proper generization outside the image of `X`.
* `f` has NO pole along the component with generic point `z` iff `f` lies in the local ring at `z`,
  i.e. there are an open `V ∋ z` and a section `g` on `V` that agrees with `f` on `X ∩ V`.
  (On a normal variety, for a prime divisor this is the usual `ord_z f ≥ 0`.)
-/

namespace OMA.S_mo_14751

open AlgebraicGeometry CategoryTheory Limits

/-- A scheme is normal if all its local rings are integrally closed domains (integrality of the
schemes considered here is assumed separately). -/
def IsNormalScheme (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- `f`, a regular function on `X`, is regular at the point `z` of a scheme `Y` containing `X`
through `ι`: it extends to a section on some open neighbourhood of `z`. -/
def RegularAt {X Y : Scheme.{0}} (ι : X ⟶ Y) (f : Γ(X, ⊤)) (z : Y) : Prop :=
  ∃ (V : Y.Opens) (_ : z ∈ V) (g : Γ(Y, V)),
    ι.app V g = X.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ V ≤ ⊤)).op f

/-- `z` is the generic point of an irreducible component of `Y \ ι(X)`. -/
def IsBoundaryComponent {X Y : Scheme.{0}} (ι : X ⟶ Y) (z : Y) : Prop :=
  z ∉ Set.range ι.base ∧ ∀ w : Y, w ∉ Set.range ι.base → w ⤳ z → w = z

/-- `f` has a pole along every irreducible component of `Y \ ι(X)`. -/
def PoleAlongBoundary {X Y : Scheme.{0}} (ι : X ⟶ Y) (f : Γ(X, ⊤)) : Prop :=
  ∀ z : Y, IsBoundaryComponent ι z → ¬ RegularAt ι f z

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    -- the normal affine variety `X`
    (X : Scheme.{0}) (s : X ⟶ Spec (CommRingCat.of k)),
    IsAffine X → IsIntegral X → IsSeparated s → LocallyOfFiniteType s → QuasiCompact s →
    IsNormalScheme X →
    -- the complete normal varieties `X̄¹`, `X̄²` containing `X` as a dense open subset
    ∀ (Y₁ Y₂ : Scheme.{0}) (s₁ : Y₁ ⟶ Spec (CommRingCat.of k)) (s₂ : Y₂ ⟶ Spec (CommRingCat.of k)),
    IsIntegral Y₁ → IsProper s₁ → IsNormalScheme Y₁ →
    IsIntegral Y₂ → IsProper s₂ → IsNormalScheme Y₂ →
    ∀ (ι₁ : X ⟶ Y₁) (ι₂ : X ⟶ Y₂),
    IsOpenImmersion ι₁ → DenseRange ι₁.base → ι₁ ≫ s₁ = s →
    IsOpenImmersion ι₂ → DenseRange ι₂.base → ι₂ ≫ s₂ = s →
    -- the regular function `f` with a pole along every boundary component of each `X̄ⁱ`
    ∀ (f : Γ(X, ⊤)), PoleAlongBoundary ι₁ f → PoleAlongBoundary ι₂ f →
    -- the closure `X̄` of the diagonal embedding of `X` in `X̄¹ ×ₖ X̄²`, assumed normal
    ∀ (Z : Scheme.{0}) (j : X ⟶ Z) (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂) (h : p₁ ≫ s₁ = p₂ ≫ s₂),
    IsIntegral Z → IsOpenImmersion j → DenseRange j.base → j ≫ p₁ = ι₁ → j ≫ p₂ = ι₂ →
    IsClosedImmersion (pullback.lift p₁ p₂ h) → IsNormalScheme Z →
    -- conclusion
    PoleAlongBoundary j f := by
  sorry

end OMA.S_mo_14751
