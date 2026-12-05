import Mathlib

/-! # When are two complex Tori biholomorphic?
https://mathoverflow.net/questions/369959

We use the universal-cover presentation of a torus: a biholomorphism is represented by a biholomorphism of the universal covers preserving the equivalence relation in both directions. A full lattice is equivalently a discrete cocompact subgroup.
-/
namespace OMA.S_mo_369959
abbrev V (g : ℕ) := Fin g → ℂ

def FullLattice {g : ℕ} (L : AddSubgroup (V g)) : Prop :=
  DiscreteTopology L ∧ ∃ K : Set (V g), IsCompact K ∧ ∀ x, ∃ k ∈ K, x-k ∈ L

def CoverBiholomorphic {g : ℕ} (L M : AddSubgroup (V g)) : Prop :=
  ∃ F : V g ≃ V g, Differentiable ℂ F ∧ Differentiable ℂ F.symm ∧
    ∀ x y, x-y ∈ L ↔ F x-F y ∈ M

theorem main : ∀ (g : ℕ), 1 ≤ g → ∀ L M : AddSubgroup (V g),
    FullLattice L → FullLattice M →
    (CoverBiholomorphic L M ↔ ∃ A : V g ≃ₗ[ℂ] V g, A '' (L : Set (V g)) = M) := by sorry
end OMA.S_mo_369959
