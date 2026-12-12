import OMAStatements.S_mo_458635
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

-- Reduction mo-458635.R1 of Non-Kähler complex structure on $S^2 \times T^4$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_458635_R1

open Metric Set
open scoped Manifold ContDiff
open OMA.S_mo_458635

private theorem invertible_transition {X : Type} [TopologicalSpace X]
    (c₀ cInf : OpenPartialHomeomorph ComplexModel X) (g : ℂ → Fiber →ₗ[ℂ] Fiber)
    (h₀ : c₀.source = univ)
    (hoverlap : ∀ (z : ℂ) (v : Fiber), z ≠ 0 → c₀ (z, v) = cInf (z⁻¹, g z v))
    (z : ℂ) (hz : z ≠ 0) : Function.Bijective (g z) := by
  have hinj : Function.Injective (g z) := by
    intro v w h
    have he : c₀ (z, v) = c₀ (z, w) := by
      rw [hoverlap z v hz, hoverlap z w hz, h]
    exact congrArg Prod.snd (c₀.injOn (h₀ ▸ mem_univ _) (h₀ ▸ mem_univ _) he)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The fixed topological universal cover is the identity on the sphere times
the exponential covering on each real coordinate. -/
def H1 : Prop :=
  let X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 4 → ℝ)
  SimplyConnectedSpace X ∧ IsCoveringMap
    (fun x : X => (x.1, fun i => Circle.exp (x.2 i)) : X → ProductManifold)

/-- A surjective topological cover acquires a complex atlas by lifting the
charts of the base. -/
def H2 : Prop :=
  ∀ (atlas : ChartedSpace ComplexModel ProductManifold),
    letI : ChartedSpace ComplexModel ProductManifold := atlas
    IsManifold 𝓘(ℂ, ComplexModel) ω ProductManifold →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (p : X → ProductManifold),
      IsCoveringMap p → Function.Surjective p →
      ∃ (_ : ChartedSpace ComplexModel X) (_ : IsManifold 𝓘(ℂ, ComplexModel) ω X),
        MDifferentiable 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) p

/-- The geometric construction on the fixed cover gives the two affine charts
with fiber-linear transition maps over the inversion of the base coordinate. -/
def H3 : Prop :=
  ∀ (atlas : ChartedSpace ComplexModel ProductManifold),
    letI : ChartedSpace ComplexModel ProductManifold := atlas
    IsManifold 𝓘(ℂ, ComplexModel) ω ProductManifold → CompatibleAtlas atlas →
    let X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 4 → ℝ)
    let p : X → ProductManifold := fun x => (x.1, fun i => Circle.exp (x.2 i))
    ∀ (_ : ChartedSpace ComplexModel X) (_ : IsManifold 𝓘(ℂ, ComplexModel) ω X),
      IsCoveringMap p → MDifferentiable 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) p →
      ∃ (c₀ cInf : OpenPartialHomeomorph ComplexModel X) (g : ℂ → Fiber →ₗ[ℂ] Fiber),
        c₀.source = univ ∧ cInf.source = univ ∧ c₀.target ∪ cInf.target = univ ∧
        MDifferentiableOn 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) c₀ c₀.source ∧
        MDifferentiableOn 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) cInf cInf.source ∧
        MDifferentiableOn 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) c₀.symm c₀.target ∧
        MDifferentiableOn 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) cInf.symm cInf.target ∧
        (∀ v : Fiber, c₀ (0, v) ∉ cInf.target ∧ cInf (0, v) ∉ c₀.target) ∧
        ∀ (z : ℂ) (v : Fiber), z ≠ 0 → c₀ (z, v) = cInf (z⁻¹, g z v)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_458635.main := by
  intro h1 h2 h3 atlas ha hc
  let X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 4 → ℝ)
  let p : X → ProductManifold := fun x => (x.1, fun i => Circle.exp (x.2 i))
  obtain ⟨hX, hp⟩ : SimplyConnectedSpace X ∧ IsCoveringMap p := h1
  have hsurj : Function.Surjective p := by
    intro y
    choose a h using fun i => Circle.exp_surjective (y.2 i)
    exact ⟨(y.1, a), Prod.ext rfl (funext h)⟩
  obtain ⟨cX, sX, hd⟩ := h2 atlas ha X p hp hsurj
  obtain ⟨c₀, cInf, g, h₀, hInf, huv, hc₀, hcInf, hc₀', hcInf', hzero, hoverlap⟩ :=
    h3 atlas ha hc cX sX hp hd
  classical
  let G (z : ℂ) : Fiber ≃ₗ[ℂ] Fiber :=
    if hz : z ≠ 0 then LinearEquiv.ofBijective (g z) (invertible_transition c₀ cInf g h₀ hoverlap z hz)
    else LinearEquiv.refl ℂ Fiber
  refine ⟨X, inferInstance, inferInstance, cX, sX, hX, p, hp, hsurj, hd, ?_⟩
  refine ⟨c₀, cInf, G, h₀, hInf, huv, hc₀, hcInf, hc₀', hcInf', hzero, ?_⟩
  intro z v hz
  simpa only [G, dif_pos hz, LinearEquiv.ofBijective_apply] using hoverlap z v hz

end OMA.R_mo_458635_R1
