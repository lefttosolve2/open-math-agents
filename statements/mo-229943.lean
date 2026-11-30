import Mathlib

/-!
# Free actions of closed hyperbolic 3-manifold groups on the plane

Source: https://mathoverflow.net/questions/229943
-- Credit: @max-otc

Claim (the first question asked): there is a closed hyperbolic 3-manifold whose
fundamental group acts freely on the plane by homeomorphisms. The cocompact and
orientation-preserving variants in the source are not stated here.

Conventions: the fundamental group of a closed hyperbolic 3-manifold is a torsion-free
cocompact discrete subgroup of `PSL(2,ℂ) = Isom⁺(ℍ³)`. Such a group is encoded as an abstract
group `G` with an injective homomorphism `π` into `PSL(2,ℂ)`. Discreteness and cocompactness of
the image are expressed on the preimage `S` of the image in `SL(2,ℂ)`.
Cocompact means that `SL(2,ℂ)/S` is compact: there is a compact `K` with every `A` having some
`B ∈ S` and `A * B ∈ K`. The plane is `ℝ × ℝ`. A free action is a homomorphism
`ρ : G →* (ℝ × ℝ) ≃ₜ (ℝ × ℝ)` such that no non-identity element has a fixed point.
-/

namespace OMA.S_mo_229943

/-- The preimage in `SL(2,ℂ)` of the image of `π : G →* PSL(2,ℂ)`. -/
def preimageSL {G : Type} [Group G]
    (π : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Set (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  {A | (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ π.range}

/-- `G` embeds via `π` as a torsion-free, discrete, cocompact subgroup of `PSL(2,ℂ)`,
i.e. `G` is the fundamental group of a closed hyperbolic 3-manifold. -/
def IsClosedHyperbolic3ManifoldGroup {G : Type} [Group G]
    (π : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  Function.Injective π ∧
  (∀ g : G, g ≠ 1 → orderOf g = 0) ∧
  DiscreteTopology (preimageSL π) ∧
  ∃ K : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ), IsCompact K ∧
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∃ B ∈ preimageSL π, A * B ∈ K

theorem main :
    ∃ (G : Type) (_ : Group G)
      (π : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      IsClosedHyperbolic3ManifoldGroup π ∧
      ∃ ρ : G →* ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)), ∀ g : G, g ≠ 1 → ∀ x : ℝ × ℝ, ρ g x ≠ x := by
  sorry

end OMA.S_mo_229943
