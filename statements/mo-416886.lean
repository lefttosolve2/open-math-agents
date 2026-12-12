import Mathlib

/-!
# Differential of the projection onto an adjoint associated bundle

Source: https://mathoverflow.net/questions/416886
Credit: @treybeathard-jpg

Use the right action `(g,X) · k = (g k, Ad(k⁻¹)X)` and the global bundle
coordinates `[g,X] ↦ (gK, Ad(g)X)`. The fibers of the map on representatives
are exactly these orbits. Its open quotient property identifies the quotient
with the product topologically. In the Lie setting the coordinates and their
inverse are smooth by local sections of `G → G/K`: a section `s` gives the
inverse `(q,Y) ↦ [s(q), Ad(s(q)⁻¹)Y]` locally. See Kolář, Michor and Slovák,
*Natural Operations in Differential Geometry*, §§10.5 and 10.15, for
this quotient and the global trivialization.
https://www.mat.univie.ac.at/~michor/kmsbookh.pdf

The differential is stated in charts and proved as a Fréchet derivative.
Take `E = 𝔤` and `A = Ad`. Choose a chart inverse `e` at the identity with
`e(0) = 1` and derivative the identity, for example the Lie exponential
near zero. The source chart at `g` is its left translate. The chart `c` at
`gK` gives `B = d₀(u ↦ c(g e(u)K))`, which is onto and has kernel `𝔨`
by the smooth quotient theorem. These chart data are explicit parameters
because the homogeneous-space smooth structure is external to the Lean
statement. The operator-valued derivative `D = d₀(Ad ∘ e)` satisfies
`D(u)(X) = [u,X]` by the infinitesimal adjoint representation (ibid., §4.24).
Thus the two coordinates of the differential are `[u]` in `𝔤 / 𝔨` and
`Ad(g)(v + [u,X])` in `𝔤`. This specifies the tangent-space identification
left implicit in the question. The kernel is the graph of `z ↦ −[z,X]`
over `𝔨`; the underlying general orbit-kernel observation also appears at
https://mathoverflow.net/questions/414940/the-tangent-space-of-g-times-h-m.
-/

namespace OMA.S_mo_416886

open Topology
open ContinuousLinearMap

/-- The quotient projection after trivializing the associated bundle using the extension of
its fiber representation from `K` to `G`. Here `G ⧸ K` is the space of cosets `gK`. -/
def projection {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) (A : G →* (E ≃L[ℝ] E)) (p : G × E) : (G ⧸ K) × E :=
  (p.1, A p.1 p.2)

/-- The representation in a chart whose inverse at zero is the group identity. -/
def chartAdjoint {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : G →* (E ≃L[ℝ] E)) (e : E → G) (u : E) : E →L[ℝ] E :=
  (A (e u)).toContinuousLinearMap

/-- The continuous linear map `(u,v) ↦ (B u, A (v + D(u)X))` in linear chart coordinates. -/
noncomputable def projectionDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F) (A : E ≃L[ℝ] E) (D : E →L[ℝ] (E →L[ℝ] E)) (X : E) :
    (E × E) →L[ℝ] (F × E) :=
  (B.comp (fst ℝ E E)).prod
    (A.toContinuousLinearMap.comp ((snd ℝ E E) + (D.flip X).comp (fst ℝ E E)))

/-- Algebraic and topological trivialization, together with the normalized differential. -/
def Claim : Prop :=
  (∀ {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Subgroup G)
      (A : G →* (E ≃L[ℝ] E)),
    (∀ p q : G × E, projection K A p = projection K A q ↔
      ∃ k : K, q = (p.1 * (k : G), A (k : G)⁻¹ p.2)) ∧
    (Continuous (fun p : G × E => A p.1 p.2) → IsOpenQuotientMap (projection K A))) ∧
  (∀ {G E F : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Subgroup G)
      (A : G →* (E ≃L[ℝ] E)) (g : G) (X : E) (e : E → G) (_he : e 0 = 1)
      (c : (G ⧸ K) → F) (B : E →L[ℝ] F) (_hB : HasFDerivAt (fun u => c (g * e u : G)) B 0)
      (_honto : Function.Surjective B) (D : E →L[ℝ] (E →L[ℝ] E))
      (_hD : HasFDerivAt (chartAdjoint A e) D 0),
    let f := fun p : E × E =>
      (c (projection K A (g * e p.1, p.2)).1, (projection K A (g * e p.1, p.2)).2)
    let d := projectionDerivative B (A g) D X
    HasFDerivAt f d (0, X) ∧ Function.Surjective d ∧
      (∀ p : E × E, d p = 0 ↔ p.1 ∈ B.toLinearMap.ker ∧ p.2 = -(D p.1 X)) ∧
      ∃ Ebase : (E ⧸ B.toLinearMap.ker) ≃ₗ[ℝ] F,
        ∀ p : E × E, (Ebase.symm (d p).1, (d p).2) =
          (Submodule.Quotient.mk p.1, A g (p.2 + D p.1 X)))

theorem main : Claim := by
  sorry

end OMA.S_mo_416886
