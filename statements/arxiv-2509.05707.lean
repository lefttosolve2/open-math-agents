import Mathlib

/-!
# Rigidity for compact hyperbolic complex manifolds

Source: https://arxiv.org/abs/2509.05707
Credit: @SirMacke

Conjecture 1.4 (Li–Rao–Wang): let `π : X → Y` be a smooth family of compact complex manifolds
over a compact Riemann surface `Y` (Corollary 1.3: a proper holomorphic submersion), and `H` a
compact hyperbolic complex manifold. If `Y` is isomorphic to `ℙ¹` or to an elliptic curve, then the
`H`-locus `{t ∈ Y | X_t ≅ H}` is empty or the whole of `Y`.

Modelling choices (all standard readings):
* Complex manifolds are connected, Hausdorff, second countable, with holomorphic (`ω`) transition
  maps, modelled on `ℂⁿ`; holomorphic maps are `ContMDiff _ _ ω`.
* A smooth family is a proper holomorphic submersion `π : X → Y` (`IsProperMap`, and
  `IsSubmersionAt` at every point), so every fibre `X_t` is a compact complex submanifold.
* `X_t ≅ H` (biholomorphic, `X_t` carrying its submanifold structure) is expressed by a holomorphic
  injective immersion `f : H → X` with image exactly the fibre `π⁻¹{t}`; for compact `H` this is a
  biholomorphism of `H` onto the submanifold `X_t`.
* Compact `H` is Kobayashi hyperbolic iff every holomorphic `ℂ → H` is constant (Brody's theorem,
  used in Section 2.1 of the paper to identify the two notions).
* `Y` is a compact connected Riemann surface isomorphic to `ℙ¹` iff it is simply connected, and
  isomorphic to an elliptic curve iff it carries a holomorphic (additive Lie) group structure
  (uniformization).
-/

open scoped Manifold ContDiff

namespace OMA.S_arxiv_2509_05707

theorem main :
    ∀ (n m : ℕ)
    -- the total space `X` of the family
    (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω X]
    -- the compact base Riemann surface `Y`
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    -- the compact hyperbolic complex manifold `H`
    (H : Type) [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [CompactSpace H]
    [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℂ (Fin m)) H]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω H]
    -- `H` is hyperbolic (Brody): every entire curve in `H` is constant
    (hH : ∀ g : ℂ → H, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω g → ∃ c : H, ∀ z, g z = c)
    -- `Y` is `ℙ¹` (simply connected) or an elliptic curve (holomorphic group structure)
    (hY : SimplyConnectedSpace Y ∨
      ∃ _ : AddGroup Y, LieAddGroup 𝓘(ℂ, ℂ) ω Y)
    -- the smooth family `π : X → Y`
    (π : X → Y)
    (hπ : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, ℂ) ω π)
    (hproper : IsProperMap π)
    (hsub : ∀ x : X, Manifold.IsSubmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, ℂ) ω π x),
    let locus : Set Y := {t | ∃ f : H → X,
      ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω f ∧
      Function.Injective f ∧
      (∀ h : H, Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m))
        𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω f h) ∧
      Set.range f = π ⁻¹' {t}}
    locus = ∅ ∨ locus = Set.univ := by
  sorry

end OMA.S_arxiv_2509_05707
