import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Homotopic maps between principal bundles

MathOverflow question by Zhiqiang. <https://mathoverflow.net/questions/459722>

The structure group is a compact real Lie group. We use left actions, identifying a usual
right action with the left action by inverses. A principal bundle is a continuous invariant
projection with equivariant local product homeomorphisms over open sets of the base. The
group acts on the second coordinate of the product by left multiplication.

The total spaces are simply connected Hausdorff second-countable topological manifolds.
Both homotopies are ordinary continuous homotopies, and the equivariant map covers a base map
homotopic to the identity. The conclusion is an equivariant homeomorphism covering the identity,
which gives an isomorphism of the two principal bundles over the given base.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_459722

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsPrincipal (G : Type*) {E B : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (p : E → B) : Prop :=
  Continuous p ∧ (∀ (g : G) (x : E), p (g • x) = p x) ∧
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : ↥(p ⁻¹' U) ≃ₜ (↥U × G),
        (∀ x : ↥(p ⁻¹' U), (e x).1.1 = p x.1) ∧
        ∀ (g : G) (x : ↥(p ⁻¹' U)) (hx : p (g • x.1) ∈ U),
          (e ⟨g • x.1, hx⟩).2 = g * (e x).2

theorem main :
    ∀ (dg d₁ d₂ : ℕ) (G B E₁ E₂ : Type*) [Group G] [TopologicalSpace G]
      [T2Space G] [CompactSpace G] [ChartedSpace (Model dg) G]
      [LieGroup (𝓘(ℝ, Model dg)) ((⊤ : ℕ∞) : ℕ∞ω) G]
      [TopologicalSpace B] [TopologicalSpace E₁] [TopologicalSpace E₂]
      [T2Space E₁] [T2Space E₂] [SecondCountableTopology E₁] [SecondCountableTopology E₂]
      [ChartedSpace (Model d₁) E₁] [ChartedSpace (Model d₂) E₂]
      [SimplyConnectedSpace E₁] [SimplyConnectedSpace E₂]
      [MulAction G E₁] [MulAction G E₂],
      ∀ (p₁ : E₁ → B) (p₂ : E₂ → B), IsPrincipal G p₁ → IsPrincipal G p₂ →
        ∀ (h : C(E₁, E₂)) (b : C(B, B)),
          (∀ (g : G) (x : E₁), h (g • x) = g • h x) →
          (∀ x : E₁, p₂ (h x) = b (p₁ x)) →
          (∃ e : E₁ ≃ₜ E₂, h.Homotopic ⟨e, e.continuous⟩) →
          b.Homotopic (ContinuousMap.id B) →
          ∃ e : E₁ ≃ₜ E₂, (∀ x : E₁, p₂ (e x) = p₁ x) ∧
            ∀ (g : G) (x : E₁), e (g • x) = g • e x := by
  sorry

end OMA.S_mo_459722
