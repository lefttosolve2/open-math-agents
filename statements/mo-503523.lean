import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.Analysis.Complex.Basic

/-!
# Is "being a universally closed map" a property preserved by analytification?

Source: https://mathoverflow.net/questions/503523
Author: Elías Guisado Villalgordo

Let `X` and `Y` be `ℂ`-schemes locally of finite type, and let `f : X ⟶ Y` be a morphism of
`ℂ`-schemes with complex analytification `f^an : X^an → Y^an` (SGA 1, Exposé XII, 1.2). By
SGA 1, Exposé XII, Propositions 3.1 and 3.2, `f` is separated if and only if `f^an` is separated,
and for `f` of finite type, `f` is proper if and only if `f^an` is proper. Motivated by these
comparisons (and noting that reflection holds via base change and SGA 1, Exposé XII, Corollary 2.3,
whereas the Chow-lemma proof of properness in SGA 1, Exposé XII, 3.2 does not apply without
separatedness), Elías Guisado Villalgordo asked whether, for `f` of finite type, `f` is universally
closed (Stacks Project Tag 01KB) if and only if `f^an` is universally closed (Stacks Project
Tag 005O).
-/

namespace OMA.S_mo_503523

open AlgebraicGeometry CategoryTheory

/-- The underlying point set of the complex analytification `X^an` of a `ℂ`-scheme
`pX : X ⟶ Spec ℂ` (SGA 1, Exposé XII, 1.1–1.2), realized as the type of `ℂ`-scheme sections
`Spec ℂ ⟶ X` of `pX`. -/
def Analytification {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) : Type :=
  {x : Spec (.of ℂ) ⟶ X // x ≫ pX = 𝟙 (Spec (.of ℂ))}

/-- Evaluation of a local regular section `a ∈ Γ(X, U)` at a `ℂ`-valued point `x : Spec ℂ ⟶ X`
factoring through an open subscheme `U ⊆ X`, via the induced ring map `Γ(X, U) ⟶ Γ(Spec ℂ, ⊤)`
and the canonical identification `Γ(Spec ℂ, ⊤) ≅ ℂ`. -/
noncomputable def evalSection {X : Scheme.{0}} (x : Spec (.of ℂ) ⟶ X) (U : X.Opens)
    (hx : (⊤ : (Spec (.of ℂ)).Opens) ≤ x ⁻¹ᵁ U) (a : Γ(X, U)) : ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((x.appLE U ⊤ hx).hom a)

/-- The complex Euclidean topology on the open chart `U(ℂ) ⊆ X^an` attached to an open subscheme
`U ⊆ X`, induced by pointwise evaluation against all regular sections `Γ(X, U) → ℂ` (for any
finite-type affine presentation `Γ(X, U) ≅ ℂ[T_1, …, T_n] / I`, this agrees with the Euclidean
subspace topology on the closed zero locus `V(I) ⊆ ℂ^n`). -/
noncomputable abbrev chartTopology {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (U : X.Opens) :
    TopologicalSpace {x : Analytification pX // (⊤ : (Spec (.of ℂ)).Opens) ≤ x.1 ⁻¹ᵁ U} :=
  TopologicalSpace.induced (fun u (a : Γ(X, U)) => evalSection u.1.1 U u.2 a) Pi.topologicalSpace

/-- The complex-analytic topology on `X^an = Analytification pX`, glued from the Euclidean chart
topologies across all affine open subschemes `U ⊆ X`: a subset of `X^an` is open if and only if
its pullback to `U(ℂ)` is open in `chartTopology pX U` for every affine open `U ⊆ X`. -/
noncomputable instance instTopologicalSpaceAnalytification {X : Scheme.{0}}
    (pX : X ⟶ Spec (.of ℂ)) : TopologicalSpace (Analytification pX) :=
  ⨆ U : {V : X.Opens // IsAffineOpen V},
    TopologicalSpace.coinduced Subtype.val (chartTopology pX U.1)

/-- The analytified map `f^an : X^an → Y^an` induced by a morphism `f : X ⟶ Y` of `ℂ`-schemes
satisfying `f ≫ pY = pX`. -/
noncomputable def analytificationMap {X Y : Scheme.{0}} {pX : X ⟶ Spec (.of ℂ)}
    {pY : Y ⟶ Spec (.of ℂ)} (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (x : Analytification pX) : Analytification pY :=
  ⟨x.1 ≫ f, (Category.assoc x.1 f pY).trans ((congrArg (x.1 ≫ ·) hf).trans x.2)⟩

/-- A map `g : E → F` of topological spaces is universally closed (Stacks Project Tag 005O) if
`g` is continuous and, for every topological space `T` and every continuous map `h : T → F`, the
second projection `E ×_F T → T` from the topological fiber product is a closed map. -/
def IsTopologicallyUniversallyClosed {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (g : E → F) : Prop :=
  Continuous g ∧
    ∀ (T : Type) [TopologicalSpace T] (h : T → F), Continuous h →
      IsClosedMap (fun p : {q : E × T // g q.1 = h q.2} => p.1.2)

/-- A finite-type morphism `f : X ⟶ Y` between `ℂ`-schemes `X` and `Y` locally of finite type is
universally closed if and only if its complex analytification `f^an : X^an → Y^an` is universally
closed. -/
theorem main :
    ∀ {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
      [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
      (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [QuasiCompact f],
      UniversallyClosed f ↔ IsTopologicallyUniversallyClosed (analytificationMap f hf) := by
  sorry

end OMA.S_mo_503523
