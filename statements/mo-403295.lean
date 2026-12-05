import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Local rigidity of crossed homomorphisms from compact Lie groups

MathOverflow question by Urs Schreiber. <https://mathoverflow.net/questions/403295>

Both groups are finite-dimensional real Lie groups with Hausdorff, second-countable
underlying spaces. The action is a group homomorphism to multiplicative automorphisms
with jointly continuous evaluation. The space of continuous crossed homomorphisms
carries the compact-open topology from `C(G, Γ)`. For each crossed homomorphism,
the statement gives a neighborhood in which each crossed homomorphism is conjugate
to it by the twisted conjugation formula in the question.
-/

open scoped ContDiff Manifold Topology

namespace OMA.S_mo_403295

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsCrossed {G Γ : Type*} [Group G] [Group Γ] (α : G →* MulAut Γ) (φ : G → Γ) : Prop :=
  ∀ x y, φ (x * y) = φ x * α x (φ y)

theorem main :
    ∀ (m n : ℕ) (G Γ : Type*)
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
      [ChartedSpace (Model m) G] [LieGroup (𝓘(ℝ, Model m)) ((⊤ : ℕ∞) : ℕ∞ω) G]
      [Group Γ] [TopologicalSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
      [ChartedSpace (Model n) Γ] [LieGroup (𝓘(ℝ, Model n)) ((⊤ : ℕ∞) : ℕ∞ω) Γ],
      ∀ α : G →* MulAut Γ,
        Continuous (fun p : G × Γ => α p.1 p.2) →
        ∀ φ : C(G, Γ), IsCrossed α φ →
          ∀ᶠ ψ in 𝓝 φ, IsCrossed α ψ →
            ∃ γ : Γ, ∀ g : G, ψ g = γ⁻¹ * φ g * α g γ := by
  sorry

end OMA.S_mo_403295
