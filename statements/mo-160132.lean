import Mathlib

/-!
# Given a morphism of schemes, when does bijective + isomorphic tangent spaces = isomorphism?

Source: https://mathoverflow.net/questions/160132
Credit: @thomasfredrickson

The question: let `f : X → Y` be a morphism of schemes over a field `k` such that `f` induces
(1) a bijection between their closed points and (2) an isomorphism of their Zariski tangent
spaces. Is `f` always an isomorphism? (The follow-up request for extra hypotheses and
references is not stated here.)

Known result: the question is settled negatively in its comments. user76758 gave
`Spec k' → Spec k` for a nontrivial finite (separable) extension `k'/k`, where both tangent
spaces are zero: https://mathoverflow.net/questions/160132#comment409220_160132 .
Lev Borisov gave `Spec k[x]/(x^2) → Spec k[x]/(x^3)`:
https://mathoverflow.net/questions/160132#comment409216_160132 .

Formalization notes:
* `k` is an arbitrary field and `X`, `Y` are arbitrary schemes over `k`: structure morphisms
  `sX : X ⟶ Spec k`, `sY : Y ⟶ Spec k`, and `f` is a `k`-morphism (`f ≫ sY = sX`). The post
  makes no finiteness or smoothness assumption.
* (1) `f` maps the set of closed points of `X` bijectively onto the set of closed points of
  `Y` (`Set.BijOn`).
* (2) is required at every closed point `x` of `X`. The Zariski tangent space is
  `T_x X = Hom_{κ(x)}(m_x/m_x^2, κ(x))` (`TangentSpace`). The local stalk map induces
  `c : m_{f x}/m_{f x}^2 → m_x/m_x^2` (`cotangentMap`), and the differential of `f` at `x` is
  `v ↦ v ∘ c`. Its natural target is the space of `κ(f x)`-linear maps
  `m_{f x}/m_{f x}^2 → κ(x)` (`TangentTarget`, semilinear along the residue field map
  `κ(f x) → κ(x)`), which is `T_{f x} Y ⊗_{κ(f x)} κ(x)` in finite dimension.
  `TangentIso f x` says the differential is a bijection onto this target: every such map
  `g` equals `v ∘ c` for exactly one `v`. When `κ(f x) = κ(x)` this is the usual condition
  that `T_x X → T_{f x} Y` is an isomorphism.
* The conclusion is `IsIso f` in the category of schemes (an inverse of a `k`-morphism is
  automatically a `k`-morphism).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace OMA.S_mo_160132

/-- The cotangent map `m_{f x}/m_{f x}^2 → m_x/m_x^2` induced by the local stalk map of `f`
at `x`. -/
noncomputable def cotangentMap {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) :
    CotangentSpace (Y.presheaf.stalk (f x)) →+ CotangentSpace (X.presheaf.stalk x) :=
  (Ideal.mapCotangent (maximalIdeal _) (maximalIdeal _) (f.stalkMap x).hom.toIntAlgHom
    (IsLocalRing.maximalIdeal_comap (f.stalkMap x).hom).ge).toAddMonoidHom

/-- The Zariski tangent space `T_x X = Hom_{κ(x)}(m_x/m_x^2, κ(x))`. -/
abbrev TangentSpace (X : Scheme.{0}) (x : X) : Type :=
  Module.Dual (ResidueField (X.presheaf.stalk x)) (CotangentSpace (X.presheaf.stalk x))

/-- The target of the differential of `f` at `x`: the `κ(f x)`-linear maps
`m_{f x}/m_{f x}^2 → κ(x)`, i.e. `T_{f x} Y ⊗_{κ(f x)} κ(x)` in finite dimension. -/
abbrev TangentTarget {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) : Type :=
  CotangentSpace (Y.presheaf.stalk (f x)) →ₛₗ[ResidueField.map (f.stalkMap x).hom]
    ResidueField (X.presheaf.stalk x)

/-- The differential `v ↦ v ∘ cotangentMap f x` of `f` at `x` is a bijection from
`TangentSpace X x` onto `TangentTarget f x`. -/
def TangentIso {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) : Prop :=
  ∀ g : TangentTarget f x, ∃! v : TangentSpace X x, ∀ w, v (cotangentMap f x w) = g w

theorem main : ∀ (k : Type) [Field k] (X Y : Scheme.{0})
    (sX : X ⟶ Spec (CommRingCat.of k)) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y),
    f ≫ sY = sX →
    Set.BijOn (fun x => f x) {x : X | IsClosed ({x} : Set X)} {y : Y | IsClosed ({y} : Set Y)} →
    (∀ x : X, IsClosed ({x} : Set X) → TangentIso f x) →
    IsIso f := by
  sorry

end OMA.S_mo_160132
