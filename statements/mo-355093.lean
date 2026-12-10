import Mathlib

/-!
# Degree of a connected component of the `[2]`-pullback of `P ↦ σ(P) - P` on a genus-3 cover

Source: https://mathoverflow.net/questions/355093

Let `Y₀` be a smooth projective complex curve of genus 2 and `p : Y₁ → Y₀` a nontrivial connected
étale double cover (so `Y₁` has genus 3), with deck involution `σ : Y₁ ≃ₜ Y₁` over `Y₀`. Let `J₁`
be the Jacobian complex torus of `Y₁` (a 3-dimensional complex torus `(Fin 3 → ℂ) ⧸ Λ₁` equipped
with an Abel-Jacobi map `AJ : Y₁ → J₁` inducing an isomorphism on first homology `H₁(Y₁; ℤ) ≃ Λ₁`).
Consider `f : Y₁ → J₁` given by `f(P) = AJ(σ P) - AJ(P)` and multiplication by two `g : J₁ → J₁`,
`g(z) = z + z`. Let `Y₂` be a connected component of the fiber product of `f` and `g`, and let `d`
be the degree of `Y₂` over `Y₁`.

Question: Given `Y₀`, what is the minimal value of `d`?

Answer: `d = 4` always (independent of `Y₀`, of which of the 15 nontrivial étale double covers
`Y₁ → Y₀` is chosen, and of the connected component `Y₂`). In fact, the fiber product always splits
into exactly 16 connected components, each a 4-sheeted covering space of `Y₁`.
-/

namespace OMA.S_mo_355093

/-- The surface relation `[a₁, b₁][a₂, b₂] = 1` in the free group on 4 generators
(`0 = a₁`, `1 = b₁`, `2 = a₂`, `3 = b₂`). -/
def genusTwoRelator : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
    (FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹)

/-- The fundamental group of a closed orientable surface (smooth projective complex curve)
of genus 2: `⟨a₁, b₁, a₂, b₂ | [a₁, b₁][a₂, b₂] = 1⟩`. -/
abbrev GenusTwoGroup : Type :=
  PresentedGroup ({genusTwoRelator} : Set (FreeGroup (Fin 4)))

/-- A 3-dimensional complex torus `(Fin 3 → ℂ) ⧸ Λ₁` defined by a full-rank `ℤ`-lattice `Λ₁`. -/
abbrev ComplexTorus (Λ₁ : Submodule ℤ (Fin 3 → ℂ)) : Type :=
  (Fin 3 → ℂ) ⧸ Λ₁.toAddSubgroup

/-- The topological fiber product of `f : Y₁ → J₁` and `g : J₁ → J₁`. -/
abbrev FiberProd {Y₁ J₁ : Type*} (f : Y₁ → J₁) (g : J₁ → J₁) : Type _ :=
  { x : Y₁ × J₁ // f x.1 = g x.2 }

/-- Resolution of MathOverflow 355093: for every genus-2 curve `Y₀`, every nontrivial connected
degree-2 étale cover `p : Y₁ → Y₀` with deck involution `σ`, every Jacobian complex 3-torus
`J₁ = (Fin 3 → ℂ) ⧸ Λ₁` with Abel-Jacobi map `AJ : Y₁ → J₁`, and every connected component `Y₂` of
the fiber product `Y₁ ×_{f, J₁, [2]} J₁` (where `f(P) = AJ(σ P) - AJ(P)` and `g(z) = z + z`),
the projection `Y₂ → Y₁` is a covering map of exact degree `d = 4` (every fiber over `Y₁` has
cardinality `4`), and the fiber product has exactly `16` connected components. Moreover, `Y₀`
admits exactly `15` distinct nontrivial connected degree-2 étale covers (index-2 subgroups of
`GenusTwoGroup`), so the minimal value of `d` is `4`. -/
theorem main :
    (∀ {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
        [PathConnectedSpace Y₀] [LocallyPathConnectedSpace Y₀]
        [PathConnectedSpace Y₁] [LocallyPathConnectedSpace Y₁]
        (y₀ : Y₀) (_ : FundamentalGroup Y₀ y₀ ≃* GenusTwoGroup)
        (p : Y₁ → Y₀) (_ : IsCoveringMap p) (_ : ∀ y : Y₀, Nat.card (p ⁻¹' {y}) = 2)
        (σ : Y₁ ≃ₜ Y₁) (_ : ∀ P : Y₁, p (σ P) = p P) (_ : σ ≠ Homeomorph.refl Y₁)
        (Λ₁ : Submodule ℤ (Fin 3 → ℂ)) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
        (AJ : C(Y₁, ComplexTorus Λ₁)) (P₀ : Y₁) (hAJ₀ : AJ P₀ = 0)
        (_ : Function.Bijective (Abelianization.map (FundamentalGroup.mapOfEq AJ hAJ₀))),
      let f : Y₁ → ComplexTorus Λ₁ := fun P => AJ (σ P) - AJ P
      let g : ComplexTorus Λ₁ → ComplexTorus Λ₁ := fun z => z + z
      (∀ x₀ : FiberProd f g,
        IsCoveringMap (fun y : connectedComponent x₀ => y.1.1.1) ∧
        ∀ P : Y₁, Nat.card { y : connectedComponent x₀ // y.1.1.1 = P } = 4) ∧
      Nat.card (ConnectedComponents (FiberProd f g)) = 16) ∧
    Nat.card { H : Subgroup GenusTwoGroup // H.index = 2 } = 15 := by
  sorry

end OMA.S_mo_355093
