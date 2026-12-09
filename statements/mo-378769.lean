import Mathlib

/-!
# Cancellation property of vector bundles on non-proper varieties

Source: https://mathoverflow.net/questions/378769

For a proper variety `X` over a field `k`, the Krull-Schmidt theorem implies the cancellation
property for algebraic vector bundles: whenever `E ⊕ F` is isomorphic to `G ⊕ F`, the bundles
`E` and `G` are isomorphic. This problem asks whether the same cancellation property holds when
the proper variety `X` is replaced by `X ×_k 𝔸¹_k`.

We model a proper variety over a field `k` as an integral scheme `X` equipped with a proper
morphism `f : X ⟶ Spec k`, form `X ×_k 𝔸¹_k` as the scheme-theoretic fiber product
`pullback f (affineLineOver k)` where `affineLineOver k : Spec k[X] ⟶ Spec k` is induced by
`Polynomial.C`, and define an algebraic vector bundle on a scheme as a sheaf of `𝒪`-modules that
is Zariski-locally isomorphic to a finite free `𝒪`-module.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.S_mo_378769

/-- The canonical structure morphism `𝔸¹_k = Spec k[X] ⟶ Spec k` of the affine line over `k`. -/
noncomputable def affineLineOver (k : Type) [Field k] :
    Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- A sheaf of `𝒪_X`-modules `E` on a scheme `X` is a vector bundle (locally free of finite
rank) if every point of `X` has an open neighborhood `U` on which the restriction of `E` is
isomorphic to a finite free `𝒪_U`-module. -/
def IsVectorBundle {X : Scheme.{0}} (E : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (r : ℕ),
    Nonempty (E.restrict U.ι ≅ SheafOfModules.free (Fin r))

/-- Does direct-sum cancellation for algebraic vector bundles hold on `X ×_k 𝔸¹_k` for every
proper variety `X` over a field `k`? -/
theorem main :
    ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
      IsProper f → IsIntegral X →
      ∀ (E F G : (pullback f (affineLineOver k)).Modules),
        IsVectorBundle E → IsVectorBundle F → IsVectorBundle G →
        Nonempty (E ⊞ F ≅ G ⊞ F) →
        Nonempty (E ≅ G) := by
  sorry

end OMA.S_mo_378769
