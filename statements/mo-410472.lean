import Mathlib

/-!
# Symplectic orbits in projective Hilbert spaces are simply connected

Source: https://mathoverflow.net/questions/410472

Let `G` be a connected Lie group and let `(π, 𝓗)` be an irreducible unitary representation of
`G` on an infinite-dimensional complex Hilbert space `𝓗`, with space of smooth vectors `𝓗^∞`.
The group `G` acts on the projective Hilbert space `P(𝓗)` by `g · [v] = [π(g) v]`, where
`[v] = ℂ · v` for `v ∈ 𝓗 \ {0}`. For `v ∈ 𝓗^∞ \ {0}`, the orbit `G · [v]` is a smooth
immersed submanifold of `P(𝓗)` (with homogeneous manifold topology `G ⧸ G_{[v]}`), and is
called symplectic if it is a symplectic submanifold of `P(𝓗)` with respect to the
Fubini-Study symplectic form.

This file formalizes the question: is every symplectic orbit `G · [v]` simply connected?
-/

namespace OMA.S_mo_410472

open scoped ContDiff Manifold

/-- Strong continuity of a unitary representation `π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)` of a topological
group `G` on a complex Hilbert space `𝓗`. -/
def IsUnitaryRep {G 𝓗 : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) : Prop :=
  ∀ w : 𝓗, Continuous (fun g : G => π g w)

/-- Topological irreducibility of a unitary representation `π`: `𝓗` is nontrivial and the only
closed `G`-invariant complex subspaces of `𝓗` are `⊥` and `⊤`. -/
def IsIrreducibleRep {G 𝓗 : Type} [Group G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) : Prop :=
  Nontrivial 𝓗 ∧
    ∀ S : Submodule ℂ 𝓗, IsClosed (S : Set 𝓗) →
      (∀ g : G, ∀ w ∈ S, π g w ∈ S) → S = ⊥ ∨ S = ⊤

/-- A vector `v ∈ 𝓗` is a smooth vector (`v ∈ 𝓗^∞`) for `π` if its orbit map `g ↦ π(g) v` is
`C^∞` from `G` into `𝓗`. -/
def IsSmoothVector {G : Type} [Group G] [TopologicalSpace G]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) (v : 𝓗) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝓗) ∞ (fun g : G => π g v)

/-- Induced projective action `g · [w] = [π(g) w]` on `P(𝓗) = Projectivization ℂ 𝓗`. -/
noncomputable def projectiveAct {G 𝓗 : Type} [Group G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) (g : G) (p : Projectivization ℂ 𝓗) : Projectivization ℂ 𝓗 :=
  Projectivization.map (π g).toLinearMap (π g).injective p

/-- The projective stabilizer `G_{[v]} = {g ∈ G : [π(g) v] = [v]}` of a nonzero vector `v`,
so that the smooth immersed orbit `G · [v]` has underlying homogeneous space `G ⧸ G_{[v]}`. -/
def projectiveStabilizer {G 𝓗 : Type} [Group G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) (v : 𝓗) (hv : v ≠ 0) : Subgroup G where
  carrier :=
    {g : G | projectiveAct π g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv}
  one_mem' :=
    (congrArg (fun f : 𝓗 ≃ₗᵢ[ℂ] 𝓗 =>
        Projectivization.map f.toLinearMap f.injective (Projectivization.mk ℂ v hv))
      (map_one π)).trans
      (congrFun (Projectivization.map_id (K := ℂ) (V := 𝓗)) (Projectivization.mk ℂ v hv))
  mul_mem' := @fun g₁ g₂ hg₁ hg₂ =>
    (congrArg (fun f : 𝓗 ≃ₗᵢ[ℂ] 𝓗 =>
        Projectivization.map f.toLinearMap f.injective (Projectivization.mk ℂ v hv))
      (map_mul π g₁ g₂)).trans
      ((congrFun (Projectivization.map_comp (π g₂).toLinearMap (π g₂).injective
        (π g₁).toLinearMap (π g₁).injective) (Projectivization.mk ℂ v hv)).symm.trans
        ((congrArg (projectiveAct π g₁) hg₂).trans hg₁))
  inv_mem' := @fun g hg =>
    (congrArg (projectiveAct π g⁻¹) hg.symm).trans
      ((congrFun (Projectivization.map_comp (π g).toLinearMap (π g).injective
        (π g⁻¹).toLinearMap (π g⁻¹).injective) (Projectivization.mk ℂ v hv)).trans
        ((congrArg (fun f : 𝓗 ≃ₗᵢ[ℂ] 𝓗 =>
            Projectivization.map f.toLinearMap f.injective (Projectivization.mk ℂ v hv))
          ((map_mul π g⁻¹ g).symm.trans (congrArg π (inv_mul_cancel g)))).trans
          ((congrArg (fun f : 𝓗 ≃ₗᵢ[ℂ] 𝓗 =>
              Projectivization.map f.toLinearMap f.injective (Projectivization.mk ℂ v hv))
            (map_one π)).trans
            (congrFun (Projectivization.map_id (K := ℂ) (V := 𝓗))
              (Projectivization.mk ℂ v hv)))))

/-- Orthogonal projection of `ξ ∈ 𝓗` onto `(ℂ · w)ᗮ`, identifying the differential of the ray
projection `𝓗 \ {0} → P(𝓗)` at `w` with the horizontal subspace `T_{[w]} P(𝓗) ≅ (ℂ · w)ᗮ`. -/
noncomputable def horizontalProj {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (w ξ : 𝓗) : 𝓗 :=
  ξ - (inner ℂ w ξ / ((‖w‖ : ℂ) ^ 2)) • w

/-- The Fubini-Study symplectic form `ω_FS` on `T_{[w]} P(𝓗) ≅ (ℂ · w)ᗮ`, evaluated on
horizontal tangent vectors `η₁, η₂ ∈ (ℂ · w)ᗮ`. -/
noncomputable def fubiniStudyForm {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (w η₁ η₂ : 𝓗) : ℝ :=
  (2 / ‖w‖ ^ 2) * (inner ℂ η₁ η₂).im

/-- The tangent space `T_{g · [v]}(G · [v])` of the immersed projective orbit at `g · [v]`,
realized inside the horizontal tangent space `(ℂ · π(g) v)ᗮ ≅ T_{[π(g) v]} P(𝓗)`. -/
def orbitTangentSpace {G : Type} [Group G] [TopologicalSpace G]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) (v : 𝓗) (g : G) : Set 𝓗 :=
  Set.range (fun X : TangentSpace 𝓘(ℝ, E) g =>
    horizontalProj (π g v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝓗) (fun h : G => π h v) g X))

/-- The smooth immersed orbit `G · [v]` is a symplectic submanifold of `P(𝓗)` if at every point
`g · [v]` the restriction of the Fubini-Study symplectic form to `T_{g · [v]}(G · [v])` is
nondegenerate. -/
def IsSymplecticOrbit {G : Type} [Group G] [TopologicalSpace G]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)) (v : 𝓗) : Prop :=
  ∀ g : G, ∀ η₁ ∈ orbitTangentSpace E π v g,
    (∀ η₂ ∈ orbitTangentSpace E π v g, fubiniStudyForm (π g v) η₁ η₂ = 0) → η₁ = 0

/-- Is every symplectic projective orbit `G · [v]` of a nonzero smooth vector `v` of an
irreducible unitary representation `(π, 𝓗)` of a connected Lie group `G` on an
infinite-dimensional complex Hilbert space `𝓗` simply connected? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ConnectedSpace G]
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (𝓗 : Type) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗],
      ¬ FiniteDimensional ℂ 𝓗 →
      ∀ (π : G →* (𝓗 ≃ₗᵢ[ℂ] 𝓗)),
        IsUnitaryRep π →
        IsIrreducibleRep π →
        ∀ (v : 𝓗) (hv : v ≠ 0),
          IsSmoothVector E π v →
          IsSymplecticOrbit E π v →
          SimplyConnectedSpace (G ⧸ projectiveStabilizer π v hv) := by
  sorry

end OMA.S_mo_410472
